import CritFPTAS.CA1V2_P16K3_WallEvents

/-! # Counting event blocks with arbitrary source words

A D3 core step consists of a row, at most one scalar chain event,
and at most two run events. Erasing lengths leaves a finite alphabet
even when the word and both neighbours vary at every step.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Spread
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words SC.Phi.N SC.Phi.N.lemmaB_inj_aux D3
open private Spread.upper from CritFPTAS.CA1V2_P16K3_WallEvents
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 4096

variable {d g : ℕ} {q : ℝ}

/-- A weighted alphabet of mass at most C gives mass at most (1+C)^k
for all words of length at most k, including the empty word. -/
private theorem word_mass {α : Type} (len : α → ℕ) (ok : α → Prop)
    (hq : 0 ≤ q) {C : ℝ} (hC : 0 ≤ C)
    (hs : ∀ S : Finset α, (∀ x ∈ S, ok x) → ∑ x ∈ S, q ^ len x ≤ C)
    (k : ℕ) (A : Finset (List α))
    (ha : ∀ xs ∈ A, xs.length ≤ k ∧ ∀ x ∈ xs, ok x) :
    ∑ xs ∈ A, q ^ (xs.map len).sum ≤ (1+C)^k := by
  classical
  induction k generalizing A with
  | zero =>
    have hsub : A ⊆ ({[]} : Finset (List α)) := by
      intro xs hx
      simpa using (ha xs hx).1
    refine le_trans (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => pow_nonneg hq _)) ?_
    simp
  | succ k ih =>
    let B := A.biUnion fun xs => xs.toFinset
    let D := A.image List.tail
    have hb : ∑ x ∈ B, q ^ len x ≤ C := by
      refine hs B ?_
      intro x hx
      obtain ⟨xs,hxs,hx⟩ := mem_biUnion.mp hx
      exact (ha xs hxs).2 _ (List.mem_toFinset.mp hx)
    have hd : ∑ xs ∈ D, q ^ (xs.map len).sum ≤ (1+C)^k := by
      refine ih D ?_
      intro xs hx
      obtain ⟨ys,hy,rfl⟩ := mem_image.mp hx
      have hy' := ha ys hy
      cases ys with
      | nil => simp
      | cons y ys =>
        exact ⟨Nat.le_of_succ_le_succ hy'.1,
          fun z hz => hy'.2 z (List.mem_cons_of_mem _ hz)⟩
    let cons : α × List α → List α := fun z => z.1 :: z.2
    have hin : Function.Injective cons := by
      intro u v h
      exact Prod.ext (List.cons.inj h).1 (List.cons.inj h).2
    have hsub : A ⊆ insert [] ((B ×ˢ D).image cons) := by
      intro xs hx
      cases xs with
      | nil => exact mem_insert_self ..
      | cons x xs =>
        have h₁ : x ∈ B := mem_biUnion.mpr ⟨x::xs,hx,List.mem_toFinset.mpr List.mem_cons_self⟩
        have h₂ : xs ∈ D := mem_image.mpr ⟨x::xs,hx,rfl⟩
        exact mem_insert_of_mem (mem_image.mpr ⟨(x,xs),mem_product.mpr ⟨h₁,h₂⟩,rfl⟩)
    have hn : [] ∉ (B ×ˢ D).image cons := by
      intro h
      obtain ⟨u,_,h⟩ := mem_image.mp h
      cases h
    refine le_trans (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => pow_nonneg hq _)) ?_
    rw [sum_insert hn,sum_image hin.injOn,sum_product,pow_succ',add_mul,one_mul]
    simp only [cons,List.map_nil,List.sum_nil,pow_zero,List.map_cons,List.sum_cons,pow_add,
      ← mul_sum,← sum_mul]
    exact add_le_add (one_le_pow₀ (le_add_of_nonneg_right hC))
      (mul_le_mul hb hd (sum_nonneg fun _ _ => pow_nonneg hq _) hC)

private def alphabet (d : ℕ) : Finset (Ev d) :=
  ({.rowA, .rowB0, .rowB2, .rowB3, .rowC0, .rowC4, .rowD2, .rowE2,
    .sM, .sTp, .sTm, .exh .L 0, .exh .R 0} : Finset (Ev d)) ∪
  ((univ : Finset (Fin (d-1))).biUnion fun i =>
    ({.rowB1 0 i, .rowC2 i, .rowC3 0 i, .rowD1 i, .rowE1 i,
      .succ .L 0 i, .succ .R 0 i} : Finset (Ev d)) ∪
    univ.image (fun j => Ev.rowC1 i 0 j)) ∪
  (sdProducts d).toFinset.image (fun p => Ev.sD p.1 p.2.1 p.2.2)

private def legal : Ev d → Prop
  | .sD xs b c => (xs,b,c) ∈ sdProducts d
  | .absorb .. | .attach .. => False
  | _ => True

private def resize (n : ℕ) : Ev d → Ev d
  | .succ r _ x => .succ r n x
  | .exh r _ => .exh r n
  | .rowB1 _ x => .rowB1 n x
  | .rowC1 x _ y => .rowC1 x n y
  | .rowC3 _ x => .rowC3 n x
  | e => e

private def letterCap (d : ℕ) (q : ℝ) : ℝ := (alphabet d).card * (1-q)⁻¹

def univRoute (d : ℕ) (q : ℝ) : ℝ := 1 + (1 + letterCap d q)^4

theorem univRoute_ge_one (d : ℕ) (q : ℝ) : 1 ≤ univRoute d q := by
  unfold univRoute
  exact le_add_of_nonneg_right (by positivity)

private theorem letter_mass (hq : 0 ≤ q) (hh : q < 1)
    (S : Finset (Ev d)) (hs : ∀ e ∈ S, legal e) :
    ∑ e ∈ S, q ^ lengthE e ≤ letterCap d q := by
  have hmem (e : Ev d) (he : legal e) : resize 0 e ∈ alphabet d := by
    unfold alphabet
    cases e with
    | sD xs b c =>
      exact mem_union_right _ (mem_image.mpr ⟨(xs,b,c),List.mem_toFinset.mpr he,rfl⟩)
    | absorb | attach => contradiction
    | rowC1 i a j =>
      exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
        ⟨i,mem_univ _,mem_union_right _ (mem_image.mpr ⟨j,mem_univ _,rfl⟩)⟩))
    | rowB1 _ i | rowC2 i | rowC3 _ i | rowD1 i | rowE1 i =>
      exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
        ⟨i,mem_univ _,mem_union_left _ (by simp [resize])⟩))
    | succ r _ i =>
      refine mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
        ⟨i,mem_univ _,mem_union_left _ ?_⟩))
      cases r <;> simp [resize]
    | exh r _ =>
      refine mem_union_left _ (mem_union_left _ ?_)
      cases r <;> simp [resize]
    | _ => exact mem_union_left _ (mem_union_left _ (by simp [resize]))
  let code (e : Ev d) := (resize 0 e,lengthE e)
  have hin : Function.Injective code := by
    have dec (e : Ev d) : resize (lengthE e) (resize 0 e) = e := by cases e <;> rfl
    intro e f h
    exact (dec e).symm.trans ((congrArg (fun p : Ev d × ℕ => resize p.2 p.1) h).trans (dec f))
  let n := S.sup lengthE + 1
  have hsub : S.image code ⊆ alphabet d ×ˢ range n := by
    intro p hp
    obtain ⟨e,he,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨hmem e (hs _ he),mem_range.mpr
      (Nat.lt_succ_of_le (Finset.le_sup (f := lengthE) he))⟩
  have hg := Spread.upper hq hh n
  rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range] at hg
  calc
    _ = ∑ p ∈ S.image code, q ^ p.2 := by rw [sum_image hin.injOn]
    _ ≤ ∑ p ∈ alphabet d ×ˢ range n, q ^ p.2 :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => pow_nonneg hq _)
    _ = (alphabet d).card * ∑ j ∈ range n, q ^ j := by rw [sum_product]; simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg _)

private def coreBlock (g : ℕ) (E : List (Ev d)) : Prop :=
  ∃ (L : Item d) (w : WWord d) (R : Item d), E ∈ coreEvs g L w R

private def short (n : ℕ) (E : List (Ev d)) : Prop :=
  E.length ≤ n ∧ ∀ e ∈ E, legal e

private theorem block_mass (hq : 0 ≤ q) (hh : q < 1)
    (S : Finset (List (Ev d))) (hs : ∀ E ∈ S, coreBlock g E) :
    ∑ E ∈ S, q ^ (E.map lengthE).sum ≤ (1 + letterCap d q)^4 := by
  have hl : 0 ≤ letterCap d q :=
    mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.mpr (sub_nonneg.mpr hh.le))
  refine word_mass lengthE legal hq hl (letter_mass hq hh) 4 S ?_
  intro E hE
  change short 4 E
  obtain ⟨L,w,R,he⟩ := hs E hE
  have single {n : ℕ} (hn : 1 ≤ n) {e : Ev d} (hl : legal e) : short n [e] := by
    simpa [short] using And.intro hn hl
  have step {n m : ℕ} {e : Ev d} {es : List (Ev d)}
      (h : short n es) (hn : n+1 ≤ m) (hl : legal e) : short m (e::es) := by
    refine ⟨(Nat.succ_le_succ h.1).trans hn,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact hl
    · exact h.2 x hx
  have pair {a b : Option (ℕ × ℕ)} {es : List (Ev d)}
      (hp : es ∈ pairEvs g L w R a b) : short 2 es := by
    obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp hp
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    cases x <;> cases y <;> simp [short,runEv,legal]
  have chain {p : ℕ} {es : List (Ev d)}
      (hc : es ∈ chainEvs g L w R p) : short 3 es := by
    rcases List.mem_append.mp hc with hc|hc
    · rcases List.mem_append.mp hc with hc|hc
      · obtain rfl := List.mem_singleton.mp hc
        exact single (by decide) trivial
      obtain ⟨x,hx,hc⟩ := List.mem_flatMap.mp hc
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hc
      refine step (n := 2) ?_ le_rfl hx
      unfold sdEvs at ht
      split at ht
      · obtain rfl := List.mem_singleton.mp ht
        simp [short]
      exact pair ht
    rcases List.mem_append.mp hc with hc|hc
    all_goals
      split at hc
      · obtain rfl := List.mem_singleton.mp hc
        exact single (by decide) trivial
      · contradiction
  cases ht : w.st <;> cases hm : w.mrk <;>
    simp only [coreEvs,hm,ht,List.mem_append,List.mem_map,List.mem_flatMap,
      List.mem_singleton] at he
  case U1.false x =>
    rcases he with ((⟨t,h,rfl⟩|⟨y,_,rfl⟩)|⟨t,h,rfl⟩)|⟨t,h,rfl⟩
    · exact step (chain h) le_rfl trivial
    · exact single (by decide) trivial
    all_goals exact step (pair h) (by decide) trivial
  case U2.false i flag =>
    rcases he with ((h|h)|⟨y,_,t,h,rfl⟩)|⟨t,h,rfl⟩
    · cases flag with
      | F =>
        change E ∈ (chainEvs g L w R i).map (.rowC0 :: ·) at h
        obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
        exact step (chain ht) le_rfl trivial
      | M =>
        obtain rfl := List.mem_singleton.mp h
        exact single (by decide) trivial
    · cases flag with
      | F => contradiction
      | M =>
        simp only [List.mem_append,List.mem_map,List.mem_flatMap] at h
        rcases h with ⟨l,_,j,_,rfl⟩|⟨l,_,t,ht,rfl⟩
        · exact single (by decide) trivial
        · exact step (pair ht) (by decide) trivial
    all_goals exact step (pair h) (by decide) trivial
  case U2.true i flag =>
    rcases he with h|⟨t,h,rfl⟩
    · cases flag with
      | F => contradiction
      | M =>
        obtain ⟨l,_,rfl⟩ := List.mem_map.mp h
        exact single (by decide) trivial
    exact step (pair h) (by decide) trivial
  case U3.false x i =>
    rcases he with ⟨l,_,rfl⟩|⟨t,h,rfl⟩
    · exact single (by decide) trivial
    · exact step (pair h) (by decide) trivial
  all_goals
    subst E
    simp [short,legal]

/-- The neighbours and the generating word may vary freely across blocks. -/
theorem bounded_events (hq : 0 < q) (hh : q < 1)
    (k T : ℕ) (A : Finset (List (List (Ev d))))
    (ha : ∀ es ∈ A, es.length ≤ k ∧ ((es.flatMap id).map lengthE).sum ≤ T ∧
      ∀ e ∈ es, ∃ (L : Item d) (w : WWord d) (R : Item d), e ∈ coreEvs g L w R) :
    (A.card : ℝ) ≤ univRoute d q ^ k * (q⁻¹)^T := by
  let len := fun e : List (Ev d) => (e.map lengthE).sum
  have ht (es : List (List (Ev d))) :
      (es.map len).sum = ((es.flatMap id).map lengthE).sum := by
    induction es <;> simp_all only [len,List.map_cons,List.sum_cons,List.flatMap_cons,id_eq,
      List.map_append,List.sum_append,List.map_nil,List.flatMap_nil]
  have hb := word_mass len (coreBlock g) hq.le
    (show 0 ≤ (1 + letterCap d q)^4 by positivity) (block_mass hq.le hh) k A
    (fun es he => ⟨(ha es he).1,(ha es he).2.2⟩)
  rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (pow_pos hq _)]
  calc
    _ = ∑ _ ∈ A, q^T := by simp
    _ ≤ ∑ es ∈ A, q ^ (es.map len).sum := by
      refine sum_le_sum fun es hes => pow_le_pow_of_le_one hq.le hh.le ?_
      rw [ht]
      exact (ha es hes).2.1
    _ ≤ _ := hb


end CritFPTAS.CA1V2J.P16.P16K3.Spread
end
