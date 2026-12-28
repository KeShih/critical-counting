import CritFPTAS.CA1V2_P15_Base

/-!
# CA-1 v2, P15. Restricting a regular slab to the path

In levels.md §4.3 the test on a regular slab sees the entire graph.
Only centers near the path may enter the counting argument. The proof
uses the component of a marked label in the restriction. If this component
is too small, all its marked neighbours in the full list are still local.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P15.Local
open Finset ConcreteD SCLevels SCLevelsN1518 SC.Phi ReadoutAsm
open scoped Classical

set_option maxHeartbeats 1200000
variable {d : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

section
variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]
-- Distance estimate from SCLevelsN1518N_n11_tree_norm, prox_connected_props.
omit [Fintype Λ] in
private lemma prox_connected_props (G : SimpleGraph V) {d : ℕ} (L : LabLevel V d Λ)
    (K0 l : ℕ) {I : Finset Λ} (hconn : isConn (L.prox G K0 l) I)
    {α₀ α : Λ} (hα₀ : α₀ ∈ I) (hα : α ∈ I) :
    L.lst α = L.lst α₀ ∧ L.slab α = L.slab α₀ ∧ L.sh α = L.sh α₀ ∧
      G.edist (L.ctr α₀) (L.ctr α) ≤ (((I.card - 1) * (K0 * l) : ℕ) : ℕ∞) := by
  obtain ⟨w0⟩ := hconn.2 α₀ hα₀ α hα
  let p := w0.toPath
  have hwalk : ∀ {x y : (I : Set Λ)} (q : ((L.prox G K0 l).induce (I : Set Λ)).Walk x y),
      L.lst y.1 = L.lst x.1 ∧ L.slab y.1 = L.slab x.1 ∧ L.sh y.1 = L.sh x.1 ∧
        G.edist (L.ctr x.1) (L.ctr y.1) ≤ ((q.length * (K0 * l) : ℕ) : ℕ∞) := by
    intro x y q
    induction q with
    | nil => exact ⟨rfl, rfl, rfl, by simp⟩
    | @cons x y z hxy q' ih =>
      obtain ⟨h1, h2, h3, h4⟩ := ih
      refine ⟨h1.trans hxy.2.1.symm, h2.trans hxy.2.2.1.symm, h3.trans hxy.2.2.2.1.symm, ?_⟩
      calc G.edist (L.ctr x.1) (L.ctr z.1)
          ≤ G.edist (L.ctr x.1) (L.ctr y.1) + G.edist (L.ctr y.1) (L.ctr z.1) :=
            SimpleGraph.edist_triangle
        _ ≤ ((K0 * l : ℕ) : ℕ∞) + ((q'.length * (K0 * l) : ℕ) : ℕ∞) :=
            add_le_add hxy.2.2.2.2 h4
        _ = (((q'.length + 1) * (K0 * l) : ℕ) : ℕ∞) := by
            rw [← Nat.cast_add]; congr 1; ring
  obtain ⟨h1, h2, h3, h4⟩ := hwalk p.1
  have hlen : p.1.length ≤ I.card - 1 := by
    have hnd : (p.1.support.map Subtype.val).Nodup := p.2.support_nodup.map Subtype.val_injective
    have hsub : (p.1.support.map Subtype.val).toFinset ⊆ I := by
      intro x hx
      obtain ⟨y, _, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
      exact y.2
    have hcard : (p.1.support.map Subtype.val).length ≤ I.card := by
      rw [← List.toFinset_card_of_nodup hnd]; exact card_le_card hsub
    rw [List.length_map, SimpleGraph.Walk.length_support] at hcard
    omega
  refine ⟨h1, h2, h3, h4.trans ?_⟩
  exact_mod_cast Nat.mul_le_mul_right (K0 * l) hlen


private theorem closed {H : SimpleGraph Λ} {S : Finset Λ} {a : Λ} (ha : a ∈ S)
    {U : Finset Λ} (h : a ∈ U) (hadj : ∀ x ∈ U, ∀ y ∈ S, H.Adj x y → y ∈ U) :
    compOf H S a ⊆ U := by
  intro b hb
  obtain ⟨hb,⟨q⟩⟩ := (mem_compOf_iff ha).mp hb
  suffices hq : ∀ {x y : (S : Set Λ)}, (H.induce (S : Set Λ)).Walk x y →
      x.val ∈ U → y.val ∈ U from hq q h
  intro x y p
  induction p with
  | nil => exact id
  | @cons x y z hxy _ ih => exact fun hx => ih (hadj _ hx y.1 y.2 hxy)

private theorem neighbour {H : SimpleGraph Λ} {S : Finset Λ} {a x y : Λ} (ha : a ∈ S)
    (hx : x ∈ compOf H S a) (hy : y ∈ S) (h : H.Adj x y) : y ∈ compOf H S a := by
  obtain ⟨hx,hx'⟩ := (mem_compOf_iff ha).mp hx
  have e : (H.induce (S : Set Λ)).Adj ⟨x,hx⟩ ⟨y,hy⟩ := h
  exact (mem_compOf_iff ha).mpr ⟨hy,hx'.trans e.reachable⟩

omit [Fintype V] [DecidableEq V] [DecidableEq Λ] in
private theorem mark_mem {S : Λ → (V → Bool) → ℝ} {a : ℝ} {x : Λ} {σ : V → Bool} :
    x ∈ markedSet a S σ ↔ a < |S x σ| := by
  rw [markedSet,mem_filter, and_iff_right (mem_univ _)]
  rfl

end

/-- Short candidates are taken from the path. The regular candidates
are the restriction of a common level to a region of the graph. -/
def combine (U : LabLevel V d A) (L : LabLevel V d B) (s : Finset B) :
    LabLevel V d (A ⊕ ↥s) where
  lst := Sum.elim U.lst (fun b => L.lst b.val)
  slab := Sum.elim U.slab (fun b => L.slab b.val)
  sh := Sum.elim (fun _ => true) (fun _ => false)
  ctr := Sum.elim U.ctr (fun b => L.ctr b.val)
  aPre := Sum.elim U.aPre (fun b => L.aPre b.val)
  T₁ := Sum.elim U.T₁ (fun b => L.T₁ b.val)
  T₂ := Sum.elim U.T₂ (fun b => L.T₂ b.val)
  sgn := Sum.elim U.sgn (fun b => L.sgn b.val)

variable (G : SimpleGraph V) [DecidableRel G.Adj] (P : LabGeom) (l : ℕ)
    (U : LabLevel V d A) (L : LabLevel V d B) (s : Finset B) (a : ℝ)

omit [Fintype B] in
theorem short [Fintype (A ⊕ ↥s)] [DecidableEq (A ⊕ ↥s)] (σ : V → Bool) (u : A) :
    let M := combine U L s
    isRetained (M.prox G P.K0 l) (M.mR P.c0 l) a (M.S G) (.inl u) σ ↔
      a < |U.S G u σ| := by
  intro M
  refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
  change 1 ≤ _
  exact card_pos.mpr ⟨_,mem_compOf_self (mark_mem.mpr (show a < |M.S G (.inl u) σ| from h))⟩

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [DecidableRel G.Adj] in
private theorem adj (hL : ∀ b, L.sh b = false) (x y : ↥s) :
    ((combine U L s).prox G P.K0 l).Adj (.inr x) (.inr y) ↔
      (L.prox G P.K0 l).Adj x.1 y.1 := by
  simp [LabLevel.prox,combine,hL]

/-- A region containing the proximity ball of radius m−1 gives the same
retention decision as the graph list, even with unrelated short labels. -/
theorem regular [Fintype (A ⊕ ↥s)] [DecidableEq (A ⊕ ↥s)] (hL : ∀ b, L.sh b = false) (x : ↥s)
    (hreg : ∀ y, L.slab y = L.slab x →
      G.edist (L.ctr x) (L.ctr y) ≤
        (((L.mR P.c0 l x - 1) * (P.K0 * l) : ℕ) : ℕ∞) → y ∈ s)
    (σ : V → Bool) :
    let M := combine U L s
    isRetained (M.prox G P.K0 l) (M.mR P.c0 l) a (M.S G) (.inr x) σ ↔
      isRetained (L.prox G P.K0 l) (L.mR P.c0 l) a (L.S G) x σ := by
  intro M
  let y₀ : A ⊕ ↥s := .inr x
  let H := M.prox G P.K0 l
  let H' := L.prox G P.K0 l
  let S := markedSet a (M.S G) σ
  let S' := markedSet a (L.S G) σ
  let T := compOf H S y₀
  let T' := compOf H' S' x.1
  let m := L.mR P.c0 l x
  have hm : M.mR P.c0 l y₀ = m := by
    unfold m LabLevel.mR
    rw [hL]
    rfl
  have hmem (u : ↥s) : Sum.inr u ∈ S ↔ u.1 ∈ S' := by
    unfold S S'
    rw [mark_mem,mark_mem]
    rfl
  have hstep := adj G P l U L s hL
  unfold isRetained
  rw [show M.mR P.c0 l (.inr x) = m from hm]
  apply and_congr_right
  intro ha
  have hx : y₀ ∈ S := mark_mem.mpr ha
  have hx' : x.1 ∈ S' := (hmem x).mp hx
  have hxx : y₀ ∈ T := mem_compOf_self hx
  have hxx' : x.1 ∈ T' := mem_compOf_self hx'
  change m ≤ T.card ↔ m ≤ T'.card
  constructor
  · intro ht
    let I := (univ : Finset ↥s).filter (fun u => u.1 ∈ T')
    have hsub : T ⊆ I.image Sum.inr := by
      apply closed hx (mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hxx'⟩,rfl⟩)
      intro u hu v hv huv
      obtain ⟨u,hum,rfl⟩ := mem_image.mp hu
      cases v with
      | inl z => exact Bool.false_ne_true huv.2.2.2.1 |>.elim
      | inr z =>
        have hz := neighbour hx' (mem_filter.mp hum).2 ((hmem z).mp hv) ((hstep _ _).mp huv)
        exact mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,hz⟩,rfl⟩
    apply (ht.trans (card_le_card hsub)).trans
    apply card_image_le.trans
    exact card_le_card_of_injOn Subtype.val (fun _ h => (mem_filter.mp h).2)
      (fun _ _ _ _ e => Subtype.ext e)
  · intro ht
    by_contra! hsmall
    let I := (univ : Finset ↥s).filter (fun u => Sum.inr u ∈ T)
    have hsub : T' ⊆ I.image Subtype.val := by
      apply closed hx' (mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hxx⟩,rfl⟩)
      intro u hu v hv huv
      obtain ⟨u,hum,rfl⟩ := mem_image.mp hu
      have hu' : Sum.inr u ∈ T := (mem_filter.mp hum).2
      obtain ⟨_,hR,_,he⟩ := prox_connected_props G M P.K0 l (isConn_compOf hx) hxx hu'
      have hs : v ∈ s := by
        apply hreg v (huv.2.2.1.symm.trans hR)
        have hc : 1 ≤ T.card := card_pos.mpr ⟨_,hxx⟩
        apply SimpleGraph.edist_triangle.trans
        apply (add_le_add he huv.2.2.2.2).trans
        rw [← Nat.cast_add]
        change (((T.card - 1) * (P.K0*l) + P.K0*l : ℕ) : ℕ∞) ≤ _
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hc]
        exact_mod_cast Nat.mul_le_mul_right (P.K0*l) (show T.card ≤ m - 1 by omega)
      let z : ↥s := ⟨v,hs⟩
      have hz := neighbour hx hu' ((hmem z).mpr hv) ((hstep _ _).mpr huv)
      exact mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,hz⟩,rfl⟩
    apply hsmall.not_ge
    apply (ht.trans (card_le_card hsub)).trans
    apply card_image_le.trans
    exact card_le_card_of_injOn Sum.inr (fun _ h => (mem_filter.mp h).2)
      (fun _ _ _ _ e => Sum.inr.inj e)


/-- The whole region of potentially relevant neighbors fits within the slab
radius. Use the same inequality as in the N11 regular-piece estimate. -/
theorem radius {C : ℕ} (hp : P.Ok C) (hs : P.cstar ≤ 1) (hl : 0 < l)
    (R : ℕ) : (threshM P.c0 l R false - 1) * (P.K0 * l) ≤ R := by
  obtain ⟨_,_,_,_,_,_,_,_,hc,_,_,_,_,hK,_⟩ := hp
  have hl' : 0 < (l : ℝ) := by positivity
  have h : ((threshM P.c0 l R false - 1 : ℕ) : ℝ) ≤ P.c0 * R / l := by
    refine le_trans ?_ (Nat.floor_le (by positivity))
    apply Nat.cast_le.mpr
    simp only [threshM,Bool.false_eq_true,if_false]
    omega
  have h' := (le_div_iff₀ hl').mp h
  have hK' : P.c0 * P.K0 ≤ 1 := hK.trans (by linarith)
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_mul,mul_comm (P.K0 : ℝ),← mul_assoc]
  apply (mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg P.K0)).trans
  rw [mul_right_comm]
  exact mul_le_of_le_one_left (Nat.cast_nonneg R) hK'

end CritFPTAS.CA1V2J.P15.Local
end
