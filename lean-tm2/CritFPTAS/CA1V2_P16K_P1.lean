import CritFPTAS.CA1V2_P16K_P1_Peel
import CritFPTAS.CA1V2_P16_alt_agy_P1a

/-!
# P16K-P1 (p16k-P1). The frozen piece (P1) of `P16K`: (P1a) and (P1b)

reports/P16K-pieces.md §2; frozen file `CA1V2_P16K_I.lean` (SHA-256 `d54fe678…a151`).

* **(P1a)** `p1a : P16K.P1a` — agy's `altAgy.p1a_proof` (CA1V2_P16_alt_agy_P1a.lean), re-exported.
* **(P1b)** `p1b_of_wallSplit : WallSplit → P16K.P1b`.
  * The decomposition `dec` of a required configuration: peel its link components one at a
    time (`peelList` along `order`: first the wall-free components, then all wall components
    but the last), each by an exact injective split. The residue is the last wall component or
    the empty placement.
  * Wall-free components are split off by agy's `W2.placed_split_equiv` (unconditional).
  * The only open input is `WallSplit` (CA1V2_P16K_P1_Peel.lean): a placement with a wall part
    on both sides of a footprint-separated split splits injectively. It is used only for
    placements with two or more wall components (decorated obstacles at separated permanent
    sites), which agy's split cannot separate.
  * Everything else is proved here: `IsComp` of the pieces (`PureReq` excludes optional
    components), class membership `clsC D k` (disjoint owner times inside a placement,
    `keep_pairwise`; signature union; key = concatenation `keyOf`; `Allows`), exact weight
    factorization (`rawExact_append_unlinked`), footprint and dart subadditivity, and
    injectivity (`peelList_injOn`).

No `sorry`, no new axioms.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K.P1
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16
open CritFPTAS.CA1V2J.P16.altAgy
open Classical

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option autoImplicit false

/-! ## 1. (P1a) -/

/-- **(P1a)**, agy's unconditional proof (`altAgy.p1a_proof`). -/
theorem p1a : P1a := altAgy.p1a_proof

/-! ## 2. The order of the components -/

section Order
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (x : Instc d)
  (w : Word d x.t)

/-- A component containing a wall part. -/
def IsWallComp (c : List (Part d x.t)) (T : Finset (Fin (x.t + 1))) : Prop :=
  ∃ A ∈ c, selT hd Q ε h x T A = true ∧ IsWall x A

def wallComps (c : List (Part d x.t)) : Finset (Finset (Fin (x.t + 1))) :=
  (comps hd Q ε h x w c).filter (IsWallComp hd Q ε h x c)

def freeComps (c : List (Part d x.t)) : Finset (Finset (Fin (x.t + 1))) :=
  (comps hd Q ε h x w c).filter fun T => ¬ IsWallComp hd Q ε h x c T

/-- The peeling order of two families: all of the first, then the second but its last. -/
def orderOf (Fr Wa : Finset (Finset (Fin (x.t + 1)))) : List (Finset (Fin (x.t + 1))) :=
  Fr.toList ++ Wa.toList.dropLast

def order (c : List (Part d x.t)) : List (Finset (Fin (x.t + 1))) :=
  orderOf x (freeComps hd Q ε h x w c) (wallComps hd Q ε h x w c)

variable {hd Q ε h x w}

theorem not_mem_dropLast_getLast {α : Type*} {l : List α} (hnd : l.Nodup) {a : α}
    (ha : l.getLast? = some a) : a ∉ l.dropLast := by
  have hne : l ≠ [] := by intro he; rw [he] at ha; simp at ha
  have hl := List.dropLast_append_getLast hne
  have hla : l.getLast hne = a := by
    rw [List.getLast?_eq_some_getLast hne] at ha
    exact Option.some.inj ha
  rw [← hl, hla] at hnd
  intro hm
  exact (List.nodup_append.mp hnd).2.2 a hm a (List.mem_singleton_self a) rfl

theorem mem_dropLast_or_last {α : Type*} {l : List α} {a : α} (ha : a ∈ l) :
    a ∈ l.dropLast ∨ l.getLast? = some a := by
  have hne : l ≠ [] := List.ne_nil_of_mem ha
  have hl := List.dropLast_append_getLast hne
  rw [← hl] at ha
  rcases List.mem_append.mp ha with h1 | h1
  · exact Or.inl h1
  · right
    rw [List.getLast?_eq_some_getLast hne, List.mem_singleton.mp h1]

theorem mem_of_mem_dropLast {α : Type*} {l : List α} {a : α} (ha : a ∈ l.dropLast) : a ∈ l :=
  List.dropLast_sublist l |>.subset ha

theorem order_nodup (c : List (Part d x.t)) : (order hd Q ε h x w c).Nodup := by
  unfold order orderOf
  rw [List.nodup_append]
  refine ⟨Finset.nodup_toList _, (Finset.nodup_toList _).sublist (List.dropLast_sublist _), ?_⟩
  intro a ha b hb hab
  subst hab
  have h1 := (mem_filter.mp (Finset.mem_toList.mp ha)).2
  have h2 := (mem_filter.mp (Finset.mem_toList.mp (mem_of_mem_dropLast hb))).2
  exact h1 h2

theorem mem_order {c : List (Part d x.t)} {T : Finset (Fin (x.t + 1))}
    (hT : T ∈ order hd Q ε h x w c) : T ∈ comps hd Q ε h x w c := by
  unfold order orderOf at hT
  rcases List.mem_append.mp hT with h1 | h1
  · exact (mem_filter.mp (Finset.mem_toList.mp h1)).1
  · exact (mem_filter.mp (Finset.mem_toList.mp (mem_of_mem_dropLast h1))).1

theorem mem_order_or_last {c : List (Part d x.t)} {T : Finset (Fin (x.t + 1))}
    (hT : T ∈ comps hd Q ε h x w c) :
    T ∈ order hd Q ε h x w c ∨ (wallComps hd Q ε h x w c).toList.getLast? = some T := by
  by_cases hw' : IsWallComp hd Q ε h x c T
  · have hm : T ∈ (wallComps hd Q ε h x w c).toList :=
      Finset.mem_toList.mpr (mem_filter.mpr ⟨hT, hw'⟩)
    rcases mem_dropLast_or_last hm with h1 | h1
    · left; unfold order orderOf; exact List.mem_append_right _ h1
    · exact Or.inr h1
  · left; unfold order orderOf
    exact List.mem_append_left _ (Finset.mem_toList.mpr (mem_filter.mpr ⟨hT, hw'⟩))

theorem last_mem_wall {c : List (Part d x.t)} {T : Finset (Fin (x.t + 1))}
    (hT : (wallComps hd Q ε h x w c).toList.getLast? = some T) :
    T ∈ comps hd Q ε h x w c ∧ IsWallComp hd Q ε h x c T :=
  mem_filter.mp (Finset.mem_toList.mp (List.mem_of_getLast? hT))

theorem last_not_mem_order {c : List (Part d x.t)} {T : Finset (Fin (x.t + 1))}
    (hT : (wallComps hd Q ε h x w c).toList.getLast? = some T) :
    T ∉ order hd Q ε h x w c := by
  unfold order orderOf
  intro hm
  rcases List.mem_append.mp hm with h1 | h1
  · exact (mem_filter.mp (Finset.mem_toList.mp h1)).2 (last_mem_wall hT).2
  · exact not_mem_dropLast_getLast (Finset.nodup_toList _) hT h1

theorem cRest_order_last {c : List (Part d x.t)} {Tl : Finset (Fin (x.t + 1))}
    (hT : (wallComps hd Q ε h x w c).toList.getLast? = some Tl) :
    cRest hd Q ε h x c (order hd Q ε h x w c) = c.filter (selT hd Q ε h x Tl) := by
  unfold cRest
  refine List.filter_congr fun A hA => ?_
  have hTl := (last_mem_wall hT).1
  by_cases hs : selT hd Q ε h x Tl A = true
  · rw [hs, List.all_eq_true]
    intro T hTo
    have hne : T ≠ Tl := fun he => last_not_mem_order hT (he ▸ hTo)
    show (!selT hd Q ε h x T A) = true
    cases hsT : selT hd Q ε h x T A
    · rfl
    · exact (hne (selT_unique (mem_order hTo) hTl hsT hs)).elim
  · rw [Bool.eq_false_iff.mpr hs]
    obtain ⟨T, hTc, hsT⟩ := exists_comp (w := w) hA
    rcases mem_order_or_last hTc with h1 | h1
    · apply Bool.eq_false_iff.mpr
      intro hall
      rw [List.all_eq_true] at hall
      have := hall T h1
      simp [hsT] at this
    · rw [hT] at h1
      cases h1
      exact (hs hsT).elim

theorem cRest_order_nil {c : List (Part d x.t)}
    (hT : (wallComps hd Q ε h x w c).toList.getLast? = none) :
    cRest hd Q ε h x c (order hd Q ε h x w c) = [] := by
  unfold cRest
  rw [List.filter_eq_nil_iff]
  intro A hA hall
  obtain ⟨T, hTc, hsT⟩ := exists_comp (w := w) hA
  rcases mem_order_or_last hTc with h1 | h1
  · rw [List.all_eq_true] at hall
    have := hall T h1
    simp [hsT] at this
  · rw [hT] at h1; cases h1

end Order

/-! ## 3. Labels and signatures of sub-placements -/

section Labels
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
  (x : Instc d) (w : Word d x.t)

theorem key_congr {c c' : List (Part d x.t)}
    (hf : List.Forall₂ (altAgy.PartEquiv (plan hd Q ε h) p x w) c c') :
    Copies.key (plan hd Q ε h) p x.P w c = Copies.key (plan hd Q ε h) p x.P w c' := by
  funext j
  unfold Copies.key
  rw [listForall2_owners hf]

theorem sigOf_congr {c c' : List (Part d x.t)}
    (hf : List.Forall₂ (altAgy.PartEquiv (plan hd Q ε h) p x w) c c') :
    sigOf (plan hd Q ε h) p x w c = sigOf (plan hd Q ε h) p x w c' := by
  unfold sigOf
  congr 1
  refine Finset.filter_congr fun j _ => ?_
  split_ifs with hj
  · rw [listForall2_owners hf]
  · rfl

theorem key_eq (c : List (Part d x.t)) (j : Fin x.t) :
    Copies.key (plan hd Q ε h) p x.P w c j =
      if (Fin.rev j).val ∈ permBare x.P w then []
      else c.flatMap fun A => keepAt p x (plan hd Q ε h) A (Fin.rev j) := by
  unfold Copies.key
  rw [keep_owners_flatMap]

theorem flatMap_ne_nil {α β : Type*} {f : α → List β} {l : List α} :
    l.flatMap f ≠ [] ↔ ∃ a ∈ l, f a ≠ [] := by
  rw [Ne, List.flatMap_eq_nil_iff]
  push Not
  rfl

theorem flatten_eq_of_unique {α β : Type*} (f : β → List α) {l : List β} (hnd : l.Nodup)
    {b₀ : β} (hb₀ : b₀ ∈ l) (hrest : ∀ b ∈ l, b ≠ b₀ → f b = []) :
    (l.map f).flatten = f b₀ := by
  induction l with
  | nil => cases hb₀
  | cons b l ih =>
    obtain ⟨hbl, hnd'⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons, List.flatten_cons]
    rcases List.mem_cons.mp hb₀ with rfl | hb
    · have h0 : (l.map f).flatten = [] := by
        rw [List.flatten_eq_nil_iff]
        intro y hy
        obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hy
        exact hrest b' (List.mem_cons_of_mem _ hb') fun he => hbl (he ▸ hb')
      rw [h0, List.append_nil]
    · have hne : b ≠ b₀ := fun he => hbl (he ▸ hb)
      rw [hrest b List.mem_cons_self hne, List.nil_append]
      exact ih hnd' hb fun b' hb' hne' => hrest b' (List.mem_cons_of_mem _ hb') hne'

end Labels

/-! ## 4a. Helpers -/

section Helpers
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
  (x : Instc d) (w : Word d x.t)

theorem hasWall_congr {c c' : List (Part d x.t)}
    (hf : List.Forall₂ (altAgy.PartEquiv (plan hd Q ε h) p x w) c c') :
    (∃ A ∈ c, IsWall x A) ↔ (∃ A ∈ c', IsWall x A) := by
  constructor
  · rintro ⟨A, hA, hwA⟩
    exact wall_of_forall₂ hd Q ε h p x w hf hA hwA
  · rintro ⟨A, hA, hwA⟩
    exact wall_of_forall₂ hd Q ε h p x w (forall₂_symm' (fun _ _ hab => hab.symm) hf) hA hwA

theorem isWallComp_iff (c : List (Part d x.t)) (T : Finset (Fin (x.t + 1))) :
    IsWallComp hd Q ε h x c T ↔ ∃ A ∈ c.filter (selT hd Q ε h x T), IsWall x A := by
  unfold IsWallComp
  constructor
  · rintro ⟨A, hA, hs, hwA⟩; exact ⟨A, List.mem_filter.mpr ⟨hA, hs⟩, hwA⟩
  · rintro ⟨A, hA, hwA⟩
    exact ⟨A, (List.mem_filter.mp hA).1, (List.mem_filter.mp hA).2, hwA⟩

theorem list_eq_of_map_injOn {α β : Type*} (f : α → β) (S : Set α) (hinj : Set.InjOn f S) :
    ∀ {l l' : List α}, (∀ a ∈ l, a ∈ S) → (∀ a ∈ l', a ∈ S) → l.map f = l'.map f → l = l'
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, he => by simp at he
  | _ :: _, [], _, _, he => by simp at he
  | a :: l, a' :: l', hl, hl', he => by
    rw [List.map_cons, List.map_cons, List.cons.injEq] at he
    rw [hinj (hl a List.mem_cons_self) (hl' a' List.mem_cons_self) he.1,
      list_eq_of_map_injOn f S hinj (fun b hb => hl b (List.mem_cons_of_mem _ hb))
        (fun b hb => hl' b (List.mem_cons_of_mem _ hb)) he.2]

end Helpers

/-! ## 4b. Products -/

section Products
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
  (x : Instc d) (w : Word d x.t)

local notation "L₀" => (plan hd Q ε h)
local notation "C₀" => (D8.placements (plan hd Q ε h) p x w)

theorem norm_list_prod_map {α : Type*} (l : List α) (g : α → ℂ) :
    ‖(l.map g).prod‖ = (l.map fun a => ‖g a‖).prod := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons, List.prod_cons, norm_mul, ih, List.map_cons, List.prod_cons]

theorem countP_ge_two {α : Type*} (q : α → Bool) (l : List α) {a b : ℕ} (ha : a < l.length)
    (hb : b < l.length) (hab : a < b) (hqa : q l[a] = true) (hqb : q l[b] = true) :
    2 ≤ l.countP q := by
  rw [← List.take_append_drop b l, List.countP_append]
  have h1 : 0 < (l.take b).countP q := by
    refine List.countP_pos_iff.mpr ⟨l[a], ?_, hqa⟩
    have hlen : a < (l.take b).length := by simp; omega
    have he : (l.take b)[a] = l[a] := List.getElem_take ..
    rw [← he]
    exact List.getElem_mem hlen
  have h2 : 0 < (l.drop b).countP q := by
    refine List.countP_pos_iff.mpr ⟨l[b], ?_, hqb⟩
    have hlen : 0 < (l.drop b).length := by simp; omega
    have he : (l.drop b)[0] = l[b] := by simp
    rw [← he]
    exact List.getElem_mem hlen
  omega

/-- The empty placement occurs once. -/
theorem empty_unique (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w)
    {j j' : Fin (D8.placements (plan hd Q ε h) p x w).length}
    (hj : (C₀).get j = []) (hj' : (C₀).get j' = []) : j = j' := by
  have hc := (missing_proof hd Q ε h p x hx w (x.P.sdl_bareLive_of_live w hw)).1
  change (C₀).countP List.isEmpty = 1 at hc
  by_contra hne
  have hv : j.val ≠ j'.val := fun he => hne (Fin.ext he)
  rcases Nat.lt_or_gt_of_ne hv with hlt | hlt
  · have := countP_ge_two List.isEmpty (C₀) j.isLt j'.isLt hlt
      (by simpa [List.get_eq_getElem] using hj) (by simpa [List.get_eq_getElem] using hj')
    omega
  · have := countP_ge_two List.isEmpty (C₀) j'.isLt j.isLt hlt
      (by simpa [List.get_eq_getElem] using hj') (by simpa [List.get_eq_getElem] using hj)
    omega

end Products

/-! ## 4. The decomposition -/

section Dec
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
  (x : Instc d) (w : Word d x.t)

local notation "L₀" => (plan hd Q ε h)
local notation "C₀" => (D8.placements (plan hd Q ε h) p x w)

variable (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w) (θ : Fin x.t → Fin m)
  (F : Finset (Fin (x.t + 1)) → Fin (D8.placements (plan hd Q ε h) p x w).length →
    Fin (D8.placements (plan hd Q ε h) p x w).length ×
      Fin (D8.placements (plan hd Q ε h) p x w).length)

/-- The peeling of the placement at `i` along its components. -/
def pl (i : Fin (D8.placements (plan hd Q ε h) p x w).length) :
    List (Fin (D8.placements (plan hd Q ε h) p x w).length) ×
      Fin (D8.placements (plan hd Q ε h) p x w).length :=
  peelList hd Q ε h p x w hx hw θ F (order hd Q ε h x w ((C₀).get i)) i

/-- The pieces: peeled components and the residue. -/
def decIdx (i : Fin (D8.placements (plan hd Q ε h) p x w).length) :
    List (Fin (D8.placements (plan hd Q ε h) p x w).length) :=
  (pl hd Q ε h p x w hx hw θ F i).1 ++ [(pl hd Q ε h p x w hx hw θ F i).2]

/-- **The decomposition** of a required configuration into its required components. -/
def dec (i : Fin (D8.placements (plan hd Q ε h) p x w).length) :
    Finset (Comp hd Q ε h p x w) :=
  (decIdx hd Q ε h p x w hx hw θ F i).toFinset.subtype fun j =>
    IsComp hd Q ε h p x w ((C₀).get j)

/-- The underlying indices of `dec`. -/
def decS (i : Fin (D8.placements (plan hd Q ε h) p x w).length) :
    Finset (Fin (D8.placements (plan hd Q ε h) p x w).length) :=
  (decIdx hd Q ε h p x w hx hw θ F i).toFinset.filter fun j =>
    IsComp hd Q ε h p x w ((C₀).get j)

theorem dec_map_val (i : Fin (D8.placements (plan hd Q ε h) p x w).length) :
    (dec hd Q ε h p x w hx hw θ F i).map (Function.Embedding.subtype _) =
      decS hd Q ε h p x w hx hw θ F i := by
  unfold dec decS
  exact Finset.subtype_map _

theorem mem_dec_iff (i : Fin (D8.placements (plan hd Q ε h) p x w).length)
    (γ : Comp hd Q ε h p x w) :
    γ ∈ dec hd Q ε h p x w hx hw θ F i ↔ γ.1 ∈ decS hd Q ε h p x w hx hw θ F i := by
  unfold dec decS
  rw [Finset.mem_subtype, mem_filter]
  exact ⟨fun h' => ⟨h', γ.2⟩, fun h' => h'.1⟩

theorem inv_start (i : Fin (D8.placements (plan hd Q ε h) p x w).length) :
    Inv hd Q ε h p x w ((C₀).get i) [] (order hd Q ε h x w ((C₀).get i)) i := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : cRest hd Q ε h x ((C₀).get i) [] = (C₀).get i := by
      unfold cRest; simp
    rw [this]
    exact List.forall₂_same.mpr fun I _ => altAgy.PartEquiv.refl _ _ _ _ I
  · intro T hT
    exact mem_order (by simpa using hT)
  · simpa using order_nodup ((C₀).get i)
  · intro T hT
    rw [List.nil_append]
    unfold order orderOf at hT
    rcases List.mem_append.mp hT with h1 | h1
    · left
      have hfree := (mem_filter.mp (Finset.mem_toList.mp h1)).2
      intro A hA hs hwA
      exact hfree ⟨A, hA, hs, hwA⟩
    · right
      have hm := mem_of_mem_dropLast h1
      obtain ⟨Tl, hTl⟩ : ∃ Tl, (wallComps hd Q ε h x w ((C₀).get i)).toList.getLast? =
          some Tl := by
        cases hgl : (wallComps hd Q ε h x w ((C₀).get i)).toList.getLast? with
        | none =>
          rw [List.getLast?_eq_none_iff] at hgl
          rw [hgl] at hm; cases hm
        | some Tl => exact ⟨Tl, rfl⟩
      obtain ⟨hTlc, A, hA, hsA, hwA⟩ := last_mem_wall hTl
      refine ⟨A, hA, ?_, hwA⟩
      rw [List.all_eq_true]
      intro T' hT'
      have hne : T' ≠ Tl := fun he => last_not_mem_order hTl (he ▸ hT')
      show (!selT hd Q ε h x T' A) = true
      cases hsT' : selT hd Q ε h x T' A
      · rfl
      · exact (hne (selT_unique (mem_order hT') hTlc hsT' hsA)).elim

variable {F}

theorem spec_all (hF : ∀ T, WallSpec hd Q ε h p x w (F T) T)
    (i : Fin (D8.placements (plan hd Q ε h) p x w).length) :
    ValidL hd Q ε h p x w hx hw θ F (order hd Q ε h x w ((C₀).get i)) i ∧
      List.Forall₂ (fun T y => List.Forall₂ (altAgy.PartEquiv L₀ p x w)
          (((C₀).get i).filter (selT hd Q ε h x T)) ((C₀).get y))
        (order hd Q ε h x w ((C₀).get i)) (pl hd Q ε h p x w hx hw θ F i).1 ∧
      List.Forall₂ (altAgy.PartEquiv L₀ p x w)
        (cRest hd Q ε h x ((C₀).get i) (order hd Q ε h x w ((C₀).get i)))
        ((C₀).get (pl hd Q ε h p x w hx hw θ F i).2) := by
  have := peelList_spec hd Q ε h p x w hx hw θ hF ((C₀).get i) [] _ i
    (inv_start hd Q ε h p x w i)
  rw [List.nil_append] at this
  exact this

theorem ys_fp (hF : ∀ T, WallSpec hd Q ε h p x w (F T) T)
    (i : Fin (D8.placements (plan hd Q ε h) p x w).length) :
    ((pl hd Q ε h p x w hx hw θ F i).1.map fun j => Fibre.footprint L₀ ((C₀).get j)) =
      order hd Q ε h x w ((C₀).get i) := by
  have hf := (spec_all hd Q ε h p x w hx hw θ hF i).2.1
  have hall : ∀ T ∈ order hd Q ε h x w ((C₀).get i), T ∈ comps hd Q ε h x w ((C₀).get i) :=
    fun T hT => mem_order hT
  generalize (pl hd Q ε h p x w hx hw θ F i).1 = ys at hf
  generalize order hd Q ε h x w ((C₀).get i) = Ts at hf hall
  induction hf with
  | nil => rfl
  | @cons T y Ts ys' hTy _ ih =>
    rw [List.map_cons, ih (fun T' hT' => hall T' (List.mem_cons_of_mem _ hT'))]
    rw [← W2.footprint_of_forall2_sites hTy, footprint_comp (hall T List.mem_cons_self)]

theorem ys_isComp (hF : ∀ T, WallSpec hd Q ε h p x w (F T) T)
    (i : Fin (D8.placements (plan hd Q ε h) p x w).length)
    (hpure : PureReq hd Q ε h p x ((C₀).get i)) :
    ∀ y ∈ (pl hd Q ε h p x w hx hw θ F i).1, IsComp hd Q ε h p x w ((C₀).get y) := by
  intro y hy
  obtain ⟨T, hT, hTy⟩ := forall₂_mem_right' (spec_all hd Q ε h p x w hx hw θ hF i).2.1 hy
  exact isComp_of_forall₂ hd Q ε h x w p hTy (comp_isComp p hpure (mem_order hT))

theorem res_cases (hF : ∀ T, WallSpec hd Q ε h p x w (F T) T)
    (i : Fin (D8.placements (plan hd Q ε h) p x w).length) :
    (∃ Tl, (wallComps hd Q ε h x w ((C₀).get i)).toList.getLast? = some Tl ∧
        List.Forall₂ (altAgy.PartEquiv L₀ p x w) (((C₀).get i).filter (selT hd Q ε h x Tl))
          ((C₀).get (pl hd Q ε h p x w hx hw θ F i).2)) ∨
      ((wallComps hd Q ε h x w ((C₀).get i)).toList.getLast? = none ∧
        (C₀).get (pl hd Q ε h p x w hx hw θ F i).2 = []) := by
  have hr := (spec_all hd Q ε h p x w hx hw θ hF i).2.2
  cases hgl : (wallComps hd Q ε h x w ((C₀).get i)).toList.getLast? with
  | none =>
    rw [cRest_order_nil hgl] at hr
    exact Or.inr ⟨rfl, List.forall₂_nil_left_iff.mp hr⟩
  | some Tl =>
    rw [cRest_order_last hgl] at hr
    exact Or.inl ⟨Tl, rfl, hr⟩

theorem decIdx_fp_nodup (hF : ∀ T, WallSpec hd Q ε h p x w (F T) T)
    (i : Fin (D8.placements (plan hd Q ε h) p x w).length) :
    ((decIdx hd Q ε h p x w hx hw θ F i).map fun j => Fibre.footprint L₀ ((C₀).get j)).Nodup := by
  unfold decIdx
  rw [List.map_append, ys_fp hd Q ε h p x w hx hw θ hF i, List.map_singleton, List.nodup_append]
  refine ⟨order_nodup _, List.nodup_singleton _, ?_⟩
  intro T hT T' hT' hTT'
  rw [List.mem_singleton] at hT'
  subst hTT'
  rcases res_cases hd Q ε h p x w hx hw θ hF i with ⟨Tl, hgl, hr⟩ | ⟨_, hnil⟩
  · rw [← W2.footprint_of_forall2_sites hr, footprint_comp (last_mem_wall hgl).1] at hT'
    rw [hT'] at hT
    exact last_not_mem_order hgl hT
  · rw [hnil, W2.footprint_nil] at hT'
    have hne := comps_nonempty (mem_order hT)
    rw [hT'] at hne
    exact Finset.not_nonempty_empty hne

theorem decIdx_nodup (hF : ∀ T, WallSpec hd Q ε h p x w (F T) T)
    (i : Fin (D8.placements (plan hd Q ε h) p x w).length) :
    (decIdx hd Q ε h p x w hx hw θ F i).Nodup :=
  (decIdx_fp_nodup hd Q ε h p x w hx hw θ hF i).of_map _

/-- Pieces that are not components are the empty placement. -/
theorem decIdx_cases (hF : ∀ T, WallSpec hd Q ε h p x w (F T) T)
    (i : Fin (D8.placements (plan hd Q ε h) p x w).length)
    (hpure : PureReq hd Q ε h p x ((C₀).get i)) :
    ∀ j ∈ decIdx hd Q ε h p x w hx hw θ F i,
      (Fibre.footprint L₀ ((C₀).get j) ∈ comps hd Q ε h x w ((C₀).get i) ∧
        List.Forall₂ (altAgy.PartEquiv L₀ p x w)
          (((C₀).get i).filter (selT hd Q ε h x (Fibre.footprint L₀ ((C₀).get j))))
          ((C₀).get j) ∧ IsComp hd Q ε h p x w ((C₀).get j)) ∨ (C₀).get j = [] := by
  intro j hj
  unfold decIdx at hj
  rcases List.mem_append.mp hj with h1 | h1
  · obtain ⟨T, hT, hTj⟩ := forall₂_mem_right' (spec_all hd Q ε h p x w hx hw θ hF i).2.1 h1
    have hfp : Fibre.footprint L₀ ((C₀).get j) = T := by
      rw [← W2.footprint_of_forall2_sites hTj, footprint_comp (mem_order hT)]
    left
    rw [hfp]
    exact ⟨mem_order hT, hTj, isComp_of_forall₂ hd Q ε h x w p hTj
      (comp_isComp p hpure (mem_order hT))⟩
  · rw [List.mem_singleton.mp h1]
    rcases res_cases hd Q ε h p x w hx hw θ hF i with ⟨Tl, hgl, hr⟩ | ⟨_, hnil⟩
    · have hTl := (last_mem_wall hgl).1
      have hfp : Fibre.footprint L₀ ((C₀).get (pl hd Q ε h p x w hx hw θ F i).2) = Tl := by
        rw [← W2.footprint_of_forall2_sites hr, footprint_comp hTl]
      left
      rw [hfp]
      exact ⟨hTl, hr, isComp_of_forall₂ hd Q ε h x w p hr (comp_isComp p hpure hTl)⟩
    · exact Or.inr hnil

/-- (S1) Every component of the decomposition is a component of the placement. -/
theorem decS_comp (hF : ∀ T, WallSpec hd Q ε h p x w (F T) T)
    (i : Fin (D8.placements (plan hd Q ε h) p x w).length)
    (hpure : PureReq hd Q ε h p x ((C₀).get i)) {j : Fin (D8.placements (plan hd Q ε h) p x w).length}
    (hj : j ∈ decS hd Q ε h p x w hx hw θ F i) :
    Fibre.footprint L₀ ((C₀).get j) ∈ comps hd Q ε h x w ((C₀).get i) ∧
      List.Forall₂ (altAgy.PartEquiv L₀ p x w)
        (((C₀).get i).filter (selT hd Q ε h x (Fibre.footprint L₀ ((C₀).get j))))
        ((C₀).get j) := by
  obtain ⟨hjd, hjc⟩ := mem_filter.mp hj
  rcases decIdx_cases hd Q ε h p x w hx hw θ hF i hpure j (List.mem_toFinset.mp hjd) with
    ⟨h1, h2, _⟩ | hnil
  · exact ⟨h1, h2⟩
  · exact (hjc.1 hnil).elim

/-- (S2) Every component of the placement occurs. -/
theorem decS_cover (hF : ∀ T, WallSpec hd Q ε h p x w (F T) T)
    (i : Fin (D8.placements (plan hd Q ε h) p x w).length)
    (hpure : PureReq hd Q ε h p x ((C₀).get i)) {T : Finset (Fin (x.t + 1))}
    (hT : T ∈ comps hd Q ε h x w ((C₀).get i)) :
    ∃ j ∈ decS hd Q ε h p x w hx hw θ F i, Fibre.footprint L₀ ((C₀).get j) = T := by
  rcases mem_order_or_last hT with h1 | h1
  · obtain ⟨y, hy, hTy⟩ := forall₂_mem_left' (spec_all hd Q ε h p x w hx hw θ hF i).2.1 h1
    refine ⟨y, mem_filter.mpr ⟨List.mem_toFinset.mpr ?_,
      isComp_of_forall₂ hd Q ε h x w p hTy (comp_isComp p hpure hT)⟩, ?_⟩
    · unfold decIdx; exact List.mem_append_left _ hy
    · rw [← W2.footprint_of_forall2_sites hTy, footprint_comp hT]
  · rcases res_cases hd Q ε h p x w hx hw θ hF i with ⟨Tl, hgl, hr⟩ | ⟨hgl, _⟩
    · rw [h1] at hgl
      cases hgl
      refine ⟨(pl hd Q ε h p x w hx hw θ F i).2, mem_filter.mpr ⟨List.mem_toFinset.mpr ?_,
        isComp_of_forall₂ hd Q ε h x w p hr (comp_isComp p hpure hT)⟩, ?_⟩
      · unfold decIdx; exact List.mem_append_right _ (List.mem_singleton_self _)
      · rw [← W2.footprint_of_forall2_sites hr, footprint_comp hT]
    · rw [h1] at hgl; cases hgl

/-- (S3) Components of the decomposition are determined by their footprint. -/
theorem decS_inj (hF : ∀ T, WallSpec hd Q ε h p x w (F T) T)
    (i : Fin (D8.placements (plan hd Q ε h) p x w).length)
    {j j' : Fin (D8.placements (plan hd Q ε h) p x w).length}
    (hj : j ∈ decS hd Q ε h p x w hx hw θ F i) (hj' : j' ∈ decS hd Q ε h p x w hx hw θ F i)
    (he : Fibre.footprint L₀ ((C₀).get j) = Fibre.footprint L₀ ((C₀).get j')) : j = j' :=
  List.inj_on_of_nodup_map (decIdx_fp_nodup hd Q ε h p x w hx hw θ hF i)
    (List.mem_toFinset.mp (mem_filter.mp hj).1) (List.mem_toFinset.mp (mem_filter.mp hj').1) he


theorem label_decS (hF : ∀ T, WallSpec hd Q ε h p x w (F T) T)
    (i : Fin (D8.placements (plan hd Q ε h) p x w).length)
    (hpure : PureReq hd Q ε h p x ((C₀).get i)) {j : Fin (D8.placements (plan hd Q ε h) p x w).length}
    (hj : j ∈ decS hd Q ε h p x w hx hw θ F i) :
    Copies.label hd Q ε h p x w j = Copies.key L₀ p x.P w
      (((C₀).get i).filter (selT hd Q ε h x (Fibre.footprint L₀ ((C₀).get j)))) :=
  (key_congr hd Q ε h p x w (decS_comp hd Q ε h p x w hx hw θ hF i hpure hj).2).symm

theorem sig_decS (hF : ∀ T, WallSpec hd Q ε h p x w (F T) T)
    (i : Fin (D8.placements (plan hd Q ε h) p x w).length)
    (hpure : PureReq hd Q ε h p x ((C₀).get i)) {j : Fin (D8.placements (plan hd Q ε h) p x w).length}
    (hj : j ∈ decS hd Q ε h p x w hx hw θ F i) :
    Copies.signature hd Q ε h p x w j = sigOf L₀ p x w
      (((C₀).get i).filter (selT hd Q ε h x (Fibre.footprint L₀ ((C₀).get j)))) :=
  (sigOf_congr hd Q ε h p x w (decS_comp hd Q ε h p x w hx hw θ hF i hpure hj).2).symm

include hx in
/-- Two different components never own the same time. -/
theorem comp_owner_excl (i : Fin (D8.placements (plan hd Q ε h) p x w).length)
    {T T' : Finset (Fin (x.t + 1))} (hT : T ∈ comps hd Q ε h x w ((C₀).get i))
    (hT' : T' ∈ comps hd Q ε h x w ((C₀).get i)) (hne : T ≠ T') (k : Fin x.t) :
    (((C₀).get i).filter (selT hd Q ε h x T)).flatMap (fun A => keepAt p x L₀ A k) = [] ∨
      (((C₀).get i).filter (selT hd Q ε h x T')).flatMap (fun A => keepAt p x L₀ A k) = [] := by
  by_contra hcon
  push Not at hcon
  obtain ⟨A, hA, hkA⟩ := flatMap_ne_nil.mp hcon.1
  obtain ⟨B, hB, hkB⟩ := flatMap_ne_nil.mp hcon.2
  obtain ⟨hAc, hsA⟩ := List.mem_filter.mp hA
  obtain ⟨hBc, hsB⟩ := List.mem_filter.mp hB
  have hAB : A ≠ B := by
    rintro rfl
    exact hne (selT_unique hT hT' hsA hsB)
  rcases pairwise_forall_of_symm (fun _ _ h' => Or.symm h')
      (keep_pairwise hd Q ε h p x w hx i k) hAc hBc hAB with h1 | h1
  · exact hkA h1
  · exact hkB h1

theorem dec_val_mem {i : Fin (D8.placements (plan hd Q ε h) p x w).length}
    {γ : Comp hd Q ε h p x w} (hγ : γ ∈ dec hd Q ε h p x w hx hw θ F i) :
    γ.1 ∈ decS hd Q ε h p x w hx hw θ F i :=
  (mem_dec_iff hd Q ε h p x w hx hw θ F i γ).mp hγ

theorem dec_fpne (hF : ∀ T, WallSpec hd Q ε h p x w (F T) T)
    (i : Fin (D8.placements (plan hd Q ε h) p x w).length)
    (hpure : PureReq hd Q ε h p x ((C₀).get i)) :
    ∀ γ ∈ dec hd Q ε h p x w hx hw θ F i, ∀ γ' ∈ dec hd Q ε h p x w hx hw θ F i, γ ≠ γ' →
      Fibre.footprint L₀ ((C₀).get γ.1) ≠ Fibre.footprint L₀ ((C₀).get γ'.1) := by
  intro γ hγ γ' hγ' hne he
  exact hne (Subtype.ext (decS_inj hd Q ε h p x w hx hw θ hF i
    (dec_val_mem hd Q ε h p x w hx hw θ hγ) (dec_val_mem hd Q ε h p x w hx hw θ hγ') he))

theorem dec_comp (hF : ∀ T, WallSpec hd Q ε h p x w (F T) T)
    (i : Fin (D8.placements (plan hd Q ε h) p x w).length)
    (hpure : PureReq hd Q ε h p x ((C₀).get i)) :
    ∀ γ ∈ dec hd Q ε h p x w hx hw θ F i, Fibre.footprint L₀ ((C₀).get γ.1) ∈ comps hd Q ε h x w ((C₀).get i) :=
  fun γ hγ =>
    (decS_comp hd Q ε h p x w hx hw θ hF i hpure (dec_val_mem hd Q ε h p x w hx hw θ hγ)).1

theorem dec_lab (hF : ∀ T, WallSpec hd Q ε h p x w (F T) T)
    (i : Fin (D8.placements (plan hd Q ε h) p x w).length)
    (hpure : PureReq hd Q ε h p x ((C₀).get i)) :
    ∀ γ ∈ dec hd Q ε h p x w hx hw θ F i, ∀ j : Fin x.t, Copies.label hd Q ε h p x w γ.1 j =
      if (Fin.rev j).val ∈ permBare x.P w then []
      else (((C₀).get i).filter (selT hd Q ε h x (Fibre.footprint L₀ ((C₀).get γ.1)))).flatMap
        fun A => keepAt p x L₀ A (Fin.rev j) := by
  intro γ hγ j
  rw [label_decS hd Q ε h p x w hx hw θ hF i hpure (dec_val_mem hd Q ε h p x w hx hw θ hγ),
    key_eq]

theorem dec_marks (hF : ∀ T, WallSpec hd Q ε h p x w (F T) T)
    (i : Fin (D8.placements (plan hd Q ε h) p x w).length)
    (hpure : PureReq hd Q ε h p x ((C₀).get i)) :
    ∀ γ ∈ dec hd Q ε h p x w hx hw θ F i, ∀ γ' ∈ dec hd Q ε h p x w hx hw θ F i, γ ≠ γ' → ∀ j : Fin x.t,
      Copies.label hd Q ε h p x w γ.1 j = [] ∨ Copies.label hd Q ε h p x w γ'.1 j = [] := by
  intro γ hγ γ' hγ' hne j
  rw [dec_lab hd Q ε h p x w hx hw θ hF i hpure γ hγ j,
    dec_lab hd Q ε h p x w hx hw θ hF i hpure γ' hγ' j]
  by_cases hperm : (Fin.rev j).val ∈ permBare x.P w
  · left; rw [if_pos hperm]
  · rw [if_neg hperm, if_neg hperm]
    exact comp_owner_excl hd Q ε h p x w hx i
      (dec_comp hd Q ε h p x w hx hw θ hF i hpure γ hγ)
      (dec_comp hd Q ε h p x w hx hw θ hF i hpure γ' hγ')
      (dec_fpne hd Q ε h p x w hx hw θ hF i hpure γ hγ γ' hγ' hne) _

theorem dec_fps_nodup (hF : ∀ T, WallSpec hd Q ε h p x w (F T) T)
    (i : Fin (D8.placements (plan hd Q ε h) p x w).length)
    (hpure : PureReq hd Q ε h p x ((C₀).get i)) :
    ((dec hd Q ε h p x w hx hw θ F i).toList.map fun γ => Fibre.footprint L₀ ((C₀).get γ.1)).Nodup := by
  refine List.Nodup.map_on (fun γ hγ γ' hγ' he => ?_) (Finset.nodup_toList _)
  by_contra hne
  exact dec_fpne hd Q ε h p x w hx hw θ hF i hpure γ (Finset.mem_toList.mp hγ) γ'
    (Finset.mem_toList.mp hγ') hne he

theorem dec_fps_iff (hF : ∀ T, WallSpec hd Q ε h p x w (F T) T)
    (i : Fin (D8.placements (plan hd Q ε h) p x w).length)
    (hpure : PureReq hd Q ε h p x ((C₀).get i)) (T : Finset (Fin (x.t + 1))) :
    T ∈ ((dec hd Q ε h p x w hx hw θ F i).toList.map fun γ => Fibre.footprint L₀ ((C₀).get γ.1)) ↔
      T ∈ comps hd Q ε h x w ((C₀).get i) := by
  rw [List.mem_map]
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    exact dec_comp hd Q ε h p x w hx hw θ hF i hpure γ (Finset.mem_toList.mp hγ)
  · intro hT
    obtain ⟨j', hj', hfj⟩ := decS_cover hd Q ε h p x w hx hw θ hF i hpure hT
    refine ⟨⟨j', (mem_filter.mp hj').2⟩, Finset.mem_toList.mpr ?_, hfj⟩
    exact (mem_dec_iff hd Q ε h p x w hx hw θ F i _).mpr hj'

/-- The key of the placement is the concatenation of the component keys. -/
theorem dec_key (hF : ∀ T, WallSpec hd Q ε h p x w (F T) T)
    (i : Fin (D8.placements (plan hd Q ε h) p x w).length)
    (hpure : PureReq hd Q ε h p x ((C₀).get i)) (j : Fin x.t) :
    Copies.label hd Q ε h p x w i j =
      ((dec hd Q ε h p x w hx hw θ F i).toList.map fun γ => Copies.label hd Q ε h p x w γ.1 j).flatten := by
  change Copies.key L₀ p x.P w ((C₀).get i) j = _
  rw [key_eq]
  by_cases hperm : (Fin.rev j).val ∈ permBare x.P w
  · rw [if_pos hperm]
    symm
    rw [List.flatten_eq_nil_iff]
    intro l hl
    obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hl
    rw [dec_lab hd Q ε h p x w hx hw θ hF i hpure γ (Finset.mem_toList.mp hγ) j, if_pos hperm]
  · rw [if_neg hperm]
    have hmap : ((dec hd Q ε h p x w hx hw θ F i).toList.map fun γ => Copies.label hd Q ε h p x w γ.1 j) =
        (((dec hd Q ε h p x w hx hw θ F i).toList.map fun γ => Fibre.footprint L₀ ((C₀).get γ.1)).map fun T =>
          (((C₀).get i).filter (selT hd Q ε h x T)).flatMap
            fun A => keepAt p x L₀ A (Fin.rev j)) := by
      rw [List.map_map]
      refine List.map_congr_left fun γ hγ => ?_
      rw [dec_lab hd Q ε h p x w hx hw θ hF i hpure γ (Finset.mem_toList.mp hγ) j, if_neg hperm]
      rfl
    rw [hmap, flatten_map_flatMap]
    exact flatMap_perm_of_pairwise _
      (perm_flatten_comps ((C₀).get i) _ (dec_fps_nodup hd Q ε h p x w hx hw θ hF i hpure)
        (dec_fps_iff hd Q ε h p x w hx hw θ hF i hpure)).symm
      (keep_pairwise hd Q ε h p x w hx i (Fin.rev j))

theorem dec_uniq (hF : ∀ T, WallSpec hd Q ε h p x w (F T) T)
    (i : Fin (D8.placements (plan hd Q ε h) p x w).length)
    (hpure : PureReq hd Q ε h p x ((C₀).get i)) (j : Fin x.t) (γ₀ : Comp hd Q ε h p x w) (hγ₀ : γ₀ ∈ dec hd Q ε h p x w hx hw θ F i)
    (hne : Copies.label hd Q ε h p x w γ₀.1 j ≠ []) :
    Copies.label hd Q ε h p x w i j = Copies.label hd Q ε h p x w γ₀.1 j := by
  rw [dec_key hd Q ε h p x w hx hw θ hF i hpure j]
  have key := flatten_eq_of_unique (fun γ : Comp hd Q ε h p x w => Copies.label hd Q ε h p x w γ.1 j)
    (Finset.nodup_toList (dec hd Q ε h p x w hx hw θ F i)) (Finset.mem_toList.mpr hγ₀) (fun γ hγ hne' => by
      rcases dec_marks hd Q ε h p x w hx hw θ hF i hpure γ (Finset.mem_toList.mp hγ) γ₀ hγ₀
          hne' j with h1 | h1
      · exact h1
      · exact (hne h1).elim)
  exact key

theorem dec_nil (hF : ∀ T, WallSpec hd Q ε h p x w (F T) T)
    (i : Fin (D8.placements (plan hd Q ε h) p x w).length)
    (hpure : PureReq hd Q ε h p x ((C₀).get i)) (j : Fin x.t) :
    Copies.label hd Q ε h p x w i j ≠ [] ↔
      ∃ γ ∈ dec hd Q ε h p x w hx hw θ F i, Copies.label hd Q ε h p x w γ.1 j ≠ [] := by
  rw [dec_key hd Q ε h p x w hx hw θ hF i hpure j, Ne, List.flatten_eq_nil_iff]
  push Not
  constructor
  · rintro ⟨l, hl, hne⟩
    obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hl
    exact ⟨γ, Finset.mem_toList.mp hγ, hne⟩
  · rintro ⟨γ, hγ, hne⟩
    exact ⟨_, List.mem_map.mpr ⟨γ, Finset.mem_toList.mpr hγ, rfl⟩, hne⟩

theorem dec_sep (hF : ∀ T, WallSpec hd Q ε h p x w (F T) T)
    (i : Fin (D8.placements (plan hd Q ε h) p x w).length)
    (hpure : PureReq hd Q ε h p x ((C₀).get i)) :
    ∀ γ ∈ dec hd Q ε h p x w hx hw θ F i, ∀ γ' ∈ dec hd Q ε h p x w hx hw θ F i, γ ≠ γ' →
      Disjoint (marksC hd Q ε h p x w γ) (marksC hd Q ε h p x w γ') ∧
        Disjoint (sigC hd Q ε h p x w γ) (sigC hd Q ε h p x w γ') := by
  intro γ hγ γ' hγ' hne
  refine ⟨disjoint_left.mpr fun j hj hj' => ?_, disjoint_left.mpr fun n hn hn' => ?_⟩
  · simp only [marksC, mem_filter, mem_univ, true_and] at hj hj'
    rcases dec_marks hd Q ε h p x w hx hw θ hF i hpure γ hγ γ' hγ' hne j with h1 | h1
    · exact hj h1
    · exact hj' h1
  · simp only [sigC] at hn hn'
    rw [sig_decS hd Q ε h p x w hx hw θ hF i hpure (dec_val_mem hd Q ε h p x w hx hw θ hγ)] at hn
    rw [sig_decS hd Q ε h p x w hx hw θ hF i hpure (dec_val_mem hd Q ε h p x w hx hw θ hγ')] at hn'
    simp only [sigOf, mem_filter] at hn hn'
    obtain ⟨_, hn1⟩ := hn
    obtain ⟨_, hn2⟩ := hn'
    by_cases hlt : n < x.t
    · rw [dif_pos hlt, keep_owners_flatMap] at hn1 hn2
      rcases comp_owner_excl hd Q ε h p x w hx i
          (dec_comp hd Q ε h p x w hx hw θ hF i hpure γ hγ)
          (dec_comp hd Q ε h p x w hx hw θ hF i hpure γ' hγ')
          (dec_fpne hd Q ε h p x w hx hw θ hF i hpure γ hγ γ' hγ' hne) ⟨n, hlt⟩ with h1 | h1
      · exact hn1 h1
      · exact hn2 h1
    · rw [dif_neg hlt] at hn1
      exact hn1

theorem dec_sig (hF : ∀ T, WallSpec hd Q ε h p x w (F T) T)
    (i : Fin (D8.placements (plan hd Q ε h) p x w).length)
    (hpure : PureReq hd Q ε h p x ((C₀).get i)) :
    (Copies.signature hd Q ε h p x w i).val = (dec hd Q ε h p x w hx hw θ F i).biUnion (sigC hd Q ε h p x w) := by
  ext n
  simp only [mem_biUnion]
  constructor
  · intro hn
    change n ∈ (sigOf L₀ p x w ((C₀).get i)).val at hn
    simp only [sigOf, mem_filter] at hn
    obtain ⟨hnP, hn1⟩ := hn
    by_cases hlt : n < x.t
    · rw [dif_pos hlt, keep_owners_flatMap] at hn1
      obtain ⟨A, hA, hkA⟩ := flatMap_ne_nil.mp hn1
      obtain ⟨T, hT, hsT⟩ := exists_comp (w := w) hA
      obtain ⟨j, hj, hfj⟩ := decS_cover hd Q ε h p x w hx hw θ hF i hpure hT
      refine ⟨⟨j, (mem_filter.mp hj).2⟩, (mem_dec_iff hd Q ε h p x w hx hw θ F i _).mpr hj, ?_⟩
      change n ∈ (Copies.signature hd Q ε h p x w j).val
      rw [sig_decS hd Q ε h p x w hx hw θ hF i hpure hj]
      simp only [sigOf, mem_filter]
      refine ⟨hnP, ?_⟩
      rw [dif_pos hlt, keep_owners_flatMap, hfj]
      exact flatMap_ne_nil.mpr ⟨A, List.mem_filter.mpr ⟨hA, hsT⟩, hkA⟩
    · rw [dif_neg hlt] at hn1
      exact hn1.elim
  · rintro ⟨γ, hγ, hn⟩
    simp only [sigC] at hn
    rw [sig_decS hd Q ε h p x w hx hw θ hF i hpure (dec_val_mem hd Q ε h p x w hx hw θ hγ)] at hn
    simp only [sigOf, mem_filter] at hn
    obtain ⟨hnP, hn1⟩ := hn
    change n ∈ (sigOf L₀ p x w ((C₀).get i)).val
    simp only [sigOf, mem_filter]
    refine ⟨hnP, ?_⟩
    by_cases hlt : n < x.t
    · rw [dif_pos hlt, keep_owners_flatMap] at hn1 ⊢
      obtain ⟨A, hA, hkA⟩ := flatMap_ne_nil.mp hn1
      exact flatMap_ne_nil.mpr ⟨A, (List.mem_filter.mp hA).1, hkA⟩
    · rw [dif_neg hlt] at hn1
      exact hn1.elim

theorem dec_allows (hF : ∀ T, WallSpec hd Q ε h p x w (F T) T)
    (i : Fin (D8.placements (plan hd Q ε h) p x w).length)
    (hpure : PureReq hd Q ε h p x ((C₀).get i)) (J : Finset (Fin x.t)) :
    Copies.Allows x.P w (Copies.label hd Q ε h p x w i) J ↔
      ((dec hd Q ε h p x w hx hw θ F i).biUnion (singlesC hd Q ε h p x w) ⊆ J ∧
        J ⊆ (dec hd Q ε h p x w hx hw θ F i).biUnion (marksC hd Q ε h p x w)) := by
  unfold Copies.Allows Copies.support
  have hsupp : (univ.filter fun j => Copies.label hd Q ε h p x w i j ≠ []) =
      (dec hd Q ε h p x w hx hw θ F i).biUnion (marksC hd Q ε h p x w) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, marksC]
    exact dec_nil hd Q ε h p x w hx hw θ hF i hpure j
  rw [hsupp]
  constructor
  · rintro ⟨hJ, hsingle⟩
    refine ⟨fun j hj => ?_, hJ⟩
    simp only [mem_biUnion, singlesC, mem_filter, mem_univ, true_and] at hj
    obtain ⟨γ, hγ, hlen⟩ := hj
    obtain ⟨v, hv⟩ := List.length_eq_one_iff.mp hlen
    have hne : Copies.label hd Q ε h p x w γ.1 j ≠ [] := by rw [hv]; exact List.cons_ne_nil _ _
    have hperm : (Fin.rev j).val ∉ permBare x.P w := by
      intro hp
      apply hne
      rw [dec_lab hd Q ε h p x w hx hw θ hF i hpure γ hγ j, if_pos hp]
    exact hsingle j hperm v
      ((dec_uniq hd Q ε h p x w hx hw θ hF i hpure j γ hγ hne).trans hv)
  · rintro ⟨hsingle, hJ⟩
    refine ⟨hJ, fun j _ v hv => hsingle ?_⟩
    have hne : Copies.label hd Q ε h p x w i j ≠ [] := by rw [hv]; exact List.cons_ne_nil _ _
    obtain ⟨γ, hγ, hγne⟩ := (dec_nil hd Q ε h p x w hx hw θ hF i hpure j).mp hne
    simp only [mem_biUnion, singlesC, mem_filter, mem_univ, true_and]
    refine ⟨γ, hγ, ?_⟩
    rw [← dec_uniq hd Q ε h p x w hx hw θ hF i hpure j γ hγ hγne, hv]
    rfl

/-- **Class membership** of the decomposition. -/
theorem dec_mem_clsC (hF : ∀ T, WallSpec hd Q ε h p x w (F T) T)
    (i : Fin (D8.placements (plan hd Q ε h) p x w).length)
    (hpure : PureReq hd Q ε h p x ((C₀).get i))
    (D : Witness.Sig (permBare x.P w)) (k : Copies.Key d x.t)
    (hk : Copies.label hd Q ε h p x w i = k) (hs : Copies.signature hd Q ε h p x w i = D) :
    dec hd Q ε h p x w hx hw θ F i ∈ clsC hd Q ε h p x w D k := by
  refine mem_filter.mpr ⟨mem_univ _, dec_sep hd Q ε h p x w hx hw θ hF i hpure, ?_, ?_, ?_⟩
  · rw [← hs]
    exact dec_sig hd Q ε h p x w hx hw θ hF i hpure
  · rw [← hk]
    funext j
    exact dec_key hd Q ε h p x w hx hw θ hF i hpure j
  · intro J
    rw [← hk]
    exact dec_allows hd Q ε h p x w hx hw θ hF i hpure J

/-- The weight bound (with equality). -/
theorem dec_weight (hF : ∀ T, WallSpec hd Q ε h p x w (F T) T)
    (i : Fin (D8.placements (plan hd Q ε h) p x w).length)
    (hpure : PureReq hd Q ε h p x ((C₀).get i))
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x) (u : U3) (z v : ℂ) :
    ‖Fibre.raw hd Q ε h p x w η a u z v θ i‖ ≤
      ∏ γ ∈ dec hd Q ε h p x w hx hw θ F i, ‖Fibre.raw hd Q ε h p x w η a u z v θ γ.1‖ := by
  have hraw : ∀ j, Fibre.raw hd Q ε h p x w η a u z v θ j =
      rawExact hd Q ε h p x w η a u z v θ ((C₀).get j) :=
    fun j => raw_eq_rawExact hd Q ε h p x w η a u z v θ hx hw j
  have h1 : ∏ γ ∈ dec hd Q ε h p x w hx hw θ F i, ‖Fibre.raw hd Q ε h p x w η a u z v θ γ.1‖ =
      ∏ j ∈ decS hd Q ε h p x w hx hw θ F i, ‖Fibre.raw hd Q ε h p x w η a u z v θ j‖ := by
    unfold dec decS
    exact Finset.prod_subtype_eq_prod_filter (fun j => ‖Fibre.raw hd Q ε h p x w η a u z v θ j‖)
  have h2 : ∏ j ∈ decS hd Q ε h p x w hx hw θ F i, ‖Fibre.raw hd Q ε h p x w η a u z v θ j‖ =
      ∏ j ∈ (decIdx hd Q ε h p x w hx hw θ F i).toFinset,
        ‖Fibre.raw hd Q ε h p x w η a u z v θ j‖ := by
    unfold decS
    refine Finset.prod_filter_of_ne fun j hj hne => ?_
    rcases decIdx_cases hd Q ε h p x w hx hw θ hF i hpure j (List.mem_toFinset.mp hj) with
      ⟨_, _, hc⟩ | hnil
    · exact hc
    · exfalso
      apply hne
      rw [hraw, hnil, rawExact_nil]
      simp
  have h3 := List.prod_toFinset (fun j => ‖Fibre.raw hd Q ε h p x w η a u z v θ j‖)
    (decIdx_nodup hd Q ε h p x w hx hw θ hF i)
  have h4 := peelList_raw hd Q ε h p x w hx hw θ η a u z v hF ((C₀).get i) [] _ i
    (inv_start hd Q ε h p x w i)
  rw [h1, h2, h3]
  apply le_of_eq
  rw [hraw i, h4, norm_mul]
  unfold decIdx pl
  rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
    norm_list_prod_map]
  simp only [hraw]

/-- Footprint and dart subadditivity. -/
theorem dec_cards (hF : ∀ T, WallSpec hd Q ε h p x w (F T) T)
    (i : Fin (D8.placements (plan hd Q ε h) p x w).length)
    (hpure : PureReq hd Q ε h p x ((C₀).get i)) :
    (Fibre.footprint L₀ ((C₀).get i)).card ≤
        ∑ γ ∈ dec hd Q ε h p x w hx hw θ F i, (Fibre.footprint L₀ ((C₀).get γ.1)).card ∧
      (matDarts x ((C₀).get i)).card ≤
        ∑ γ ∈ dec hd Q ε h p x w hx hw θ F i, (matDarts x ((C₀).get γ.1)).card := by
  have hcases := decIdx_cases hd Q ε h p x w hx hw θ hF i hpure
  have hsum : ∀ f : Fin (D8.placements (plan hd Q ε h) p x w).length → ℕ,
      (∀ j, (C₀).get j = [] → f j = 0) →
      ∑ γ ∈ dec hd Q ε h p x w hx hw θ F i, f γ.1 =
        ((decIdx hd Q ε h p x w hx hw θ F i).map f).sum := by
    intro f hf
    unfold dec
    rw [Finset.sum_subtype_eq_sum_filter]
    rw [Finset.sum_filter_of_ne fun j hj hne => ?_]
    · exact List.sum_toFinset f (decIdx_nodup hd Q ε h p x w hx hw θ hF i)
    · rcases hcases j (List.mem_toFinset.mp hj) with ⟨_, _, hc⟩ | hnil
      · exact hc
      · exact (hne (hf j hnil)).elim
  obtain ⟨hc1, hc2⟩ := peelList_cards hd Q ε h p x w hx hw θ hF ((C₀).get i) [] _ i
    (inv_start hd Q ε h p x w i)
  rw [hsum (fun j => (Fibre.footprint L₀ ((C₀).get j)).card)
      (fun j hj => by simp only [hj, W2.footprint_nil, card_empty]),
    hsum (fun j => (matDarts x ((C₀).get j)).card)
      (fun j hj => by simp only [hj, matDarts_nil, card_empty])]
  unfold decIdx pl
  simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  exact ⟨hc1, hc2⟩

/-- **Injectivity** of the decomposition on required configurations. -/
theorem dec_inj (hF : ∀ T, WallSpec hd Q ε h p x w (F T) T)
    {i i' : Fin (D8.placements (plan hd Q ε h) p x w).length}
    (hpure : PureReq hd Q ε h p x ((C₀).get i)) (hpure' : PureReq hd Q ε h p x ((C₀).get i'))
    (he : dec hd Q ε h p x w hx hw θ F i = dec hd Q ε h p x w hx hw θ F i') : i = i' := by
  have hS : decS hd Q ε h p x w hx hw θ F i = decS hd Q ε h p x w hx hw θ F i' := by
    rw [← dec_map_val, ← dec_map_val, he]
  have hcomps : comps hd Q ε h x w ((C₀).get i) = comps hd Q ε h x w ((C₀).get i') := by
    ext T
    constructor
    · intro hT
      obtain ⟨j, hj, rfl⟩ := decS_cover hd Q ε h p x w hx hw θ hF i hpure hT
      rw [hS] at hj
      exact (decS_comp hd Q ε h p x w hx hw θ hF i' hpure' hj).1
    · intro hT
      obtain ⟨j, hj, rfl⟩ := decS_cover hd Q ε h p x w hx hw θ hF i' hpure' hT
      rw [← hS] at hj
      exact (decS_comp hd Q ε h p x w hx hw θ hF i hpure hj).1
  have hwall : ∀ T ∈ comps hd Q ε h x w ((C₀).get i),
      (IsWallComp hd Q ε h x ((C₀).get i) T ↔ IsWallComp hd Q ε h x ((C₀).get i') T) := by
    intro T hT
    obtain ⟨j, hj, hfj⟩ := decS_cover hd Q ε h p x w hx hw θ hF i hpure hT
    have h1 := (decS_comp hd Q ε h p x w hx hw θ hF i hpure hj).2
    have hj' : j ∈ decS hd Q ε h p x w hx hw θ F i' := hS ▸ hj
    have h2 := (decS_comp hd Q ε h p x w hx hw θ hF i' hpure' hj').2
    rw [hfj] at h1 h2
    rw [isWallComp_iff, isWallComp_iff, hasWall_congr hd Q ε h p x w h1,
      hasWall_congr hd Q ε h p x w h2]
  have hwc : wallComps hd Q ε h x w ((C₀).get i) = wallComps hd Q ε h x w ((C₀).get i') := by
    unfold wallComps
    rw [← hcomps]
    exact Finset.filter_congr fun T hT => hwall T hT
  have hfc : freeComps hd Q ε h x w ((C₀).get i) = freeComps hd Q ε h x w ((C₀).get i') := by
    unfold freeComps
    rw [← hcomps]
    exact Finset.filter_congr fun T hT => not_congr (hwall T hT)
  have hord : order hd Q ε h x w ((C₀).get i) = order hd Q ε h x w ((C₀).get i') := by
    unfold order
    rw [hwc, hfc]
  have hinjS : Set.InjOn (fun j => Fibre.footprint L₀ ((C₀).get j))
      ↑(decS hd Q ε h p x w hx hw θ F i) :=
    fun j hj j' hj' he' => decS_inj hd Q ε h p x w hx hw θ hF i hj hj' he'
  have hys : (pl hd Q ε h p x w hx hw θ F i).1 = (pl hd Q ε h p x w hx hw θ F i').1 := by
    refine list_eq_of_map_injOn _ _ hinjS (fun y hy => ?_) (fun y hy => ?_) ?_
    · exact mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_append_left _ hy),
        ys_isComp hd Q ε h p x w hx hw θ hF i hpure y hy⟩
    · rw [hS]
      exact mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_append_left _ hy),
        ys_isComp hd Q ε h p x w hx hw θ hF i' hpure' y hy⟩
    · rw [ys_fp hd Q ε h p x w hx hw θ hF i, ys_fp hd Q ε h p x w hx hw θ hF i', hord]
  have hres : (pl hd Q ε h p x w hx hw θ F i).2 = (pl hd Q ε h p x w hx hw θ F i').2 := by
    rcases res_cases hd Q ε h p x w hx hw θ hF i with ⟨Tl, hgl, hr⟩ | ⟨hgl, hnil⟩ <;>
      rcases res_cases hd Q ε h p x w hx hw θ hF i' with ⟨Tl', hgl', hr'⟩ | ⟨hgl', hnil'⟩
    · have hTT : Tl = Tl' := by
        rw [hwc] at hgl
        rw [hgl] at hgl'
        exact Option.some.inj hgl'
      subst hTT
      have hTl := (last_mem_wall hgl).1
      have hTl' := (last_mem_wall hgl').1
      have hm : (pl hd Q ε h p x w hx hw θ F i).2 ∈ decS hd Q ε h p x w hx hw θ F i :=
        mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_singleton_self _)),
          isComp_of_forall₂ hd Q ε h x w p hr (comp_isComp p hpure hTl)⟩
      have hm' : (pl hd Q ε h p x w hx hw θ F i').2 ∈ decS hd Q ε h p x w hx hw θ F i' :=
        mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_singleton_self _)),
          isComp_of_forall₂ hd Q ε h x w p hr' (comp_isComp p hpure' hTl')⟩
      rw [← hS] at hm'
      refine decS_inj hd Q ε h p x w hx hw θ hF i hm hm' ?_
      rw [← W2.footprint_of_forall2_sites hr, footprint_comp hTl,
        ← W2.footprint_of_forall2_sites hr', footprint_comp hTl']
    · rw [hwc] at hgl
      rw [hgl] at hgl'
      cases hgl'
    · rw [hwc] at hgl
      rw [hgl] at hgl'
      cases hgl'
    · exact empty_unique hd Q ε h p x w hx hw hnil hnil'
  have hpl : pl hd Q ε h p x w hx hw θ F i = pl hd Q ε h p x w hx hw θ F i' := Prod.ext hys hres
  have hv := (spec_all hd Q ε h p x w hx hw θ hF i).1
  have hv' := (spec_all hd Q ε h p x w hx hw θ hF i').1
  rw [hord] at hv
  unfold pl at hpl
  rw [hord] at hpl
  exact peelList_injOn hd Q ε h p x w hx hw θ hF _ hv hv' hpl

end Dec


/-! ## 6. (P1b) from the wall split -/

section Final
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
  (x : Instc d) (w : Word d x.t)

local notation "L₀" => (plan hd Q ε h)
local notation "C₀" => (D8.placements (plan hd Q ε h) p x w)

/-- **(P1b) from the wall split.** -/
theorem p1b_of_wallSplit (hWS : WallSplit) : P1b := by
  intro d m hd Q ε h p x hx ht hn w hw hm η hη a u z v θ D k
  choose F hF using hWS hd Q ε h p x hx ht hn w hw hm
  refine ⟨dec hd Q ε h p x w hx hw θ F, ?_, fun i hi => ?_⟩
  · intro i hi i' hi' he
    have hp := (mem_filter.mp (Finset.mem_coe.mp hi)).2.2.2
    have hp' := (mem_filter.mp (Finset.mem_coe.mp hi')).2.2.2
    exact dec_inj hd Q ε h p x w hx hw θ hF hp hp' he
  · obtain ⟨_, hk, hs, hpure⟩ := mem_filter.mp hi
    obtain ⟨hc1, hc2⟩ := dec_cards hd Q ε h p x w hx hw θ hF i hpure
    exact ⟨dec_mem_clsC hd Q ε h p x w hx hw θ hF i hpure D k hk hs,
      dec_weight hd Q ε h p x w hx hw θ hF i hpure η a u z v, hc1, hc2⟩

end Final

end CritFPTAS.CA1V2J.P16.P16K.P1
end
