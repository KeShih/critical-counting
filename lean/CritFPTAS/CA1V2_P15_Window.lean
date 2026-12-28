import CritFPTAS.CA1V2_P15_Base
import CritFPTAS.WalksCycleB
import CritFPTAS.SCCutsPreN_cut_raw_geom
import CritFPTAS.SCPathCountN_n1_leaf_disc
import CritFPTAS.SCPathCountN_n1_leaf_len

/-!
# CA-1 v2, P15. The positive-span charge

Adapt the midpoint argument from ConcreteCA1S2RowsArms, Desc, Routes,
Billing and N_splice to D6 (levels.md:37–43). The extra protected vertex
at s−1 can be one step beyond the discounted window. In that case we use
its edge to the core at s to keep the charge inside the window.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P15
open Finset ConcreteD SCPathCount SCLevels SCCutsPre Walks ReadoutAsm
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

namespace Contact
section
variable {V : Type} [Fintype V] [DecidableEq V]

def mid (π : List V) : ℕ := (π.length - 1) / 2

omit [Fintype V] [DecidableEq V] in
private lemma before {A : List V} {z : V} (s t : List V) {i : ℕ} (hi : i ≤ A.length) :
    (A ++ z :: s)[i]? = (A ++ z :: t)[i]? := by
  have hl : i < (A ++ [z]).length := by simp; omega
  rw [show A ++ z :: s = A ++ [z] ++ s by simp, show A ++ z :: t = A ++ [z] ++ t by simp,
      List.getElem?_append_left hl, List.getElem?_append_left hl]

omit [Fintype V] [DecidableEq V] in
private lemma chain_join {G : SimpleGraph V} {A : List V} {z : V} {s t : List V}
    (hs : (A ++ z :: s).IsChain G.Adj) (ht : (z :: t).IsChain G.Adj) :
    (A ++ z :: t).IsChain G.Adj := by
  rw [List.isChain_append] at hs ⊢
  exact ⟨hs.1, ht, fun u hu v hv => hs.2.2 u hu v (by simpa using hv)⟩

private lemma back {G : SimpleGraph V} {A B : List V} {x z u v : V} {s t : List V}
    (hx : (A ++ z :: s).head? = some x) (hu : (B ++ z :: t).head? = some u)
    (ha : (A ++ z :: s).IsChain G.Adj) (hb : (B ++ z :: t).IsChain G.Adj)
    (hc : v = u ∨ G.Adj v u) : G.dist x v ≤ A.length + B.length + 1 := by
  let l := A ++ z :: B.reverse
  have hl : l.head? = some x := (head?_append_cons_eq A z _ s).trans hx
  have he : (z :: B.reverse) = (B ++ [z]).reverse := by simp
  have hr : l.getLast? = some u := by
    rw [getLast?_append_cons_eq, he, List.getLast?_reverse, head?_append_cons_eq B z [] t]
    exact hu
  have hh : (B ++ [z]).IsChain G.Adj :=
    (show (B ++ [z] ++ t).IsChain G.Adj by simpa using hb).left_of_append
  have h : l.IsChain G.Adj :=
    chain_join ha (he.symm ▸ (List.isChain_reverse.mpr (hh.imp fun _ _ e => e.symm)))
  rcases hc with rfl|hvu
  · have := dist_le_of_chain hl hr h
    simp only [l,List.length_append,List.length_cons,List.length_reverse] at this
    omega
  · have hh' : (l ++ [v]).IsChain G.Adj := by
      refine List.isChain_append.mpr ⟨h,List.isChain_singleton _,?_⟩
      intro a ha b hb
      rw [hr] at ha
      simp at ha hb
      subst a b
      exact hvu.symm
    have hne := ne_nil_of_head hl
    have := dist_le_of_chain (a := x) (b := v)
      (by rw [List.head?_append_of_ne_nil _ hne,hl]) (by simp) hh'
    simp only [l,List.length_append,List.length_cons,List.length_reverse,List.length_nil] at this
    omega

/-- In the crossing case the first arm reaches the midpoint by geodesicity, levels.md:41. -/
theorem join {G : SimpleGraph V} [DecidableRel G.Adj] {x y u v a b : V} {A B N : List V}
    (ha : A ∈ pl G x v) (hb : B ∈ pl G u y) (hh : G.dist x v = A.length - 1)
    (hs : B.length ≤ A.length) (hc : v = u ∨ G.Adj v u)
    (hA : a ∉ A) (hB : b ∉ B) (hN : N[1]? = some a) (hM : b ∈ N) (hL : 3 ≤ N.length) :
    ∃ π ∈ pl G x y, π ≠ N ∧ mid π < A.length ∧ π[mid π]? = A[mid π]? := by
  obtain ⟨ha1,ha2,ha3,ha4⟩ := mem_pl.mp ha
  obtain ⟨hb1,hb2,hb3,hb4⟩ := mem_pl.mp hb
  by_cases hit : ∃ z ∈ A, z ∈ B
  · obtain ⟨p,z,s,rfl,hz,hd⟩ := first_hit B hit
    obtain ⟨q,t,rfl⟩ := List.append_of_mem hz
    let π := p ++ z :: t
    have hp : mid π ≤ p.length := by
      have e := back ha1 hb1 ha4 hb4 hc
      simp only [mid,π,List.length_append,List.length_cons] at hh hs e ⊢
      omega
    refine ⟨π,mem_pl.mpr ⟨(head?_append_cons_eq p z t s).trans ha1,
      (getLast?_append_cons_eq p z t).trans ((getLast?_append_cons_eq q z t).symm.trans hb2),
      List.nodup_append.mpr ⟨(List.nodup_append.mp ha3).1,(List.nodup_append.mp hb3).2.1,
        fun i hi j hj e => hd i hi (List.mem_append_right q (e.symm ▸ hj))⟩,
      chain_join ha4 (List.isChain_append.mp hb4).2.1⟩,?_,(by simp only [List.length_append, List.length_cons]; omega), before t s hp⟩
    intro e
    rw [← e] at hN hM
    by_cases h : 1 ≤ p.length
    · exact hA (List.mem_of_getElem? ((before (A := p) (z := z) s t h).trans hN))
    · unfold π at hM
      rw [List.eq_nil_of_length_eq_zero (by omega : p.length = 0)] at hM
      exact hB (List.mem_append_right q hM)
  · have hau : G.Adj v u := hc.resolve_left (by
      intro e
      exact hit ⟨v,List.mem_of_getLast? ha2,(by rw [e]; exact List.mem_of_mem_head? hb1)⟩)
    have he : mid (A ++ B) < A.length := by
      have := List.length_pos_iff.mpr (ne_nil_of_head ha1)
      rw [mid,List.length_append]
      omega
    refine ⟨A ++ B,mem_pl.mpr ⟨by rw [List.head?_append_of_ne_nil _ (ne_nil_of_head ha1), ha1],
      by rw [List.getLast?_append_of_ne_nil _ (ne_nil_of_head hb1), hb2],
      List.nodup_append.mpr ⟨ha3,hb3,fun i hi j hj e => hit ⟨i,hi,e.symm ▸ hj⟩⟩,
      List.isChain_append.mpr ⟨ha4,hb4,?_⟩⟩,?_,he,List.getElem?_append_left he⟩
    · intro i hi j hj
      rw [ha2] at hi
      rw [hb1] at hj
      simp at hi hj
      subst i j
      exact hau
    · intro e
      rw [← e,List.length_append] at hL
      rw [← e,List.getElem?_append_left (by omega)] at hN
      exact hA (List.mem_of_getElem? hN)
end

section
variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] {x : V} {pre : Option V} {T : Cut V d}

private lemma sub_card (hd : 2 ≤ d) (hg : ∀ z, G.degree z ≤ d+1)
    (hT : IsCut G d x pre T) (v : Wd d) (S : Finset (Wd d)) (m : ℕ)
    (hs : ∀ γ ∈ S, γ ∈ T.S ∧ v <+: γ ∧ γ.length = v.length + m) :
    S.card ≤ 2 * d ^ m := by
  cases m with
  | zero =>
    have hsub : S ⊆ {v} := by
      intro γ hγ
      obtain ⟨_,hp,he⟩ := hs _ hγ
      exact mem_singleton.mpr (hp.eq_of_length (by omega)).symm
    exact (card_le_card hsub).trans (by simp)
  | succ m =>
    apply le_trans _ (SCCutsPre.N.cut_bal_aux.card_desc_le (by omega) hg hT v m)
    apply card_le_card
    intro γ hγ
    obtain ⟨h,hp,he⟩ := hs _ hγ
    exact mem_filter.mpr ⟨mem_union_left _ h,hp,he⟩

private lemma sub_mass (hd : 2 ≤ d) (hg : ∀ z, G.degree z ≤ d+1)
    (hT : IsCut G d x pre T) (v : Wd d) (S : Finset (Wd d))
    (hs : ∀ γ ∈ S, γ ∈ T.S ∧ v <+: γ) :
    ∑ γ ∈ S, ((d : ℝ)⁻¹) ^ (2 * γ.length) ≤ 4 * ((d : ℝ)⁻¹) ^ (2 * v.length) := by
  let M := S.sup List.length + 1
  let r := fun γ : Wd d => γ.length - v.length
  have hm (γ : Wd d) (hγ : γ ∈ S) : r γ ∈ range M := by
    have := Finset.le_sup (f := List.length) hγ
    rw [mem_range]
    dsimp [r,M]
    omega
  rw [← sum_fiberwise_of_maps_to hm]
  apply le_trans (b := (∑ m ∈ range M, (1 / 2 : ℝ) ^ m) *
      (2 * ((d : ℝ)⁻¹) ^ (2 * v.length)))
  · rw [sum_mul]
    apply sum_le_sum
    intro m _
    let A := S.filter (fun γ => r γ = m)
    have ha (γ : Wd d) (hγ : γ ∈ A) : γ ∈ T.S ∧ v <+: γ ∧ γ.length = v.length + m := by
      obtain ⟨h,hg⟩ := mem_filter.mp hγ
      obtain ⟨h1,h2⟩ := hs _ h
      rw [← hg]
      exact ⟨h1,h2,(Nat.add_sub_of_le h2.length_le).symm⟩
    have hc := sub_card hd hg hT v A m ha
    calc
      _ = (A.card : ℝ) * ((d : ℝ)⁻¹) ^ (2 * (v.length + m)) := by
        rw [← nsmul_eq_mul, ← sum_const]
        exact sum_congr rfl fun γ hγ => by rw [(ha _ hγ).2.2]
      _ ≤ (2 * (d : ℝ) ^ m) * ((d : ℝ)⁻¹) ^ (2 * (v.length + m)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
      _ = ((d : ℝ)⁻¹) ^ m * (2 * ((d : ℝ)⁻¹) ^ (2 * v.length)) := by
        have he : (d : ℝ) ^ m * ((d : ℝ)⁻¹) ^ m = 1 := by
          rw [inv_pow,mul_inv_cancel₀ (by positivity)]
        rw [mul_add, two_mul m,pow_add,pow_add]
        linear_combination 2 * ((d : ℝ)⁻¹) ^ (2 * v.length) * ((d : ℝ)⁻¹) ^ m * he
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_inv_le_half hd m) (by positivity)
  · apply le_trans (mul_le_mul_of_nonneg_right (sum_geometric_two_le M) (by positivity))
    exact le_of_eq (by ring)

def charged (T : Cut V d) (π : List V) (γ : Wd d) : Prop :=
  mid π ≤ γ.length ∧ π[mid π]? = some (T.lab (γ.take (mid π)))

open scoped Classical in
theorem fixed (hd : 2 ≤ d) (hg : ∀ z, G.degree z ≤ d+1) (hT : IsCut G d x pre T)
    (π : List V) : ∑ γ ∈ T.S.filter (charged T π), ((d : ℝ)⁻¹) ^ (2 * γ.length) ≤
      (4 * d) * wd d π := by
  set S := T.S.filter (charged T π)
  by_cases h : S.Nonempty
  · obtain ⟨δ,hδ⟩ := h
    obtain ⟨hs,hd',he⟩ := mem_filter.mp hδ
    let v := δ.take (mid π)
    have hv : v ∈ T.S := prefix_mem_S hT _ hs _ (List.take_prefix _ _)
    have hl : v.length = mid π := by simp [v,hd']
    have hp (γ : Wd d) (hγ : γ ∈ S) : γ ∈ T.S ∧ v <+: γ := by
      obtain ⟨hs',_,he'⟩ := mem_filter.mp hγ
      have ht := prefix_mem_S hT _ hs' _ (List.take_prefix (mid π) _)
      have e : v = γ.take (mid π) := hT.inj hv ht (Option.some.inj (he.symm.trans he'))
      exact ⟨hs',e.symm ▸ List.take_prefix _ _⟩
    apply (sub_mass hd hg hT v S hp).trans
    rw [hl,mul_assoc,wd]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hle : π.length - 1 ≤ 2 * mid π + 1 := by unfold mid; omega
    have h1 : ((d : ℝ)⁻¹) ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ d))
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by positivity) h1 hle) (by positivity))
    rw [pow_succ,mul_left_comm,mul_inv_cancel₀ (by positivity),mul_one]
  · rw [Finset.not_nonempty_iff_eq_empty.mp h,sum_empty,wd]
    positivity
end

open N1LBAux
section
variable {d t : ℕ} {V : Type} [Fintype V] [DecidableEq V] {P : DirectedProblem V d}
    {bb : ℕ → V} {j : ℕ} {x : V} {b : Label V}

lemma leaf (hx : (j,some x) ∈ SCPathCount.labels P.GS (bbList bb t)) :
    P.GS.Adj (bb j) x ∧ (bbList bb t)[j]? = some (bb j) := by
  rcases mem_union.mp hx with h|h
  · obtain ⟨i,_,he⟩ := core_cases h
    simp at he
  · obtain ⟨i,y,z,he,hz,ha,_⟩ := leaf_cases h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    cases h₁.symm
    cases (Option.some.inj h₂).symm
    have hl : j < t + 1 := by simpa [bbList] using (List.getElem?_eq_some_iff.mp hz).1
    have he : (bbList bb t)[j]? = some (bb j) := by
      unfold bbList
      rw [List.getElem?_map,List.getElem?_range hl]
      rfl
    exact ⟨Option.some.inj (hz.symm.trans he) ▸ ha,he⟩

omit [Fintype V] [DecidableEq V] in
lemma first {u : V} {S : List V} (hx : S[j]? = some u) (hb : b.1 < S.length) :
    (natRoute S (j,some x) b)[1]? = some u := by
  have hh := (seg_head (List.getElem?_eq_some_iff.mp hx).1 hb).trans hx
  change ([x] ++ seg S j b.1 ++ b.2.toList)[1]? = some u
  cases he : seg S j b.1 with
  | nil => simp [he] at hh
  | cons a s => rw [he] at hh; exact hh

lemma arm {a : V} {T : Cut V d} (hT : IsCut P.GS d x (some a) T)
    {γ : Wd d} (hγ : γ ∈ T.S) :
    route d T γ ∈ pl P.GS x (T.lab γ) ∧ a ∉ route d T γ := by
  obtain ⟨h₁,h₂,h₃⟩ := mem_pfrom.mp (route_mem_pfrom hT _ (mem_union_left _ hγ))
  refine ⟨mem_pl.mpr ⟨h₁,route_getLast? _ _,h₂,h₃⟩,?_⟩
  intro h
  obtain ⟨δ,hp,he⟩ := mem_route.mp h
  exact hT.pre_out a rfl δ (prefix_mem_S hT _ hγ _ hp) he
private lemma mid_eq {γ : Wd d} {T : Cut V d} {π : List V}
    (hl : mid π < (route d T γ).length)
    (he : π[mid π]? = (route d T γ)[mid π]?) : charged T π γ := by
  refine ⟨by rw [length_route] at hl; omega,?_⟩
  rw [he,List.getElem?_eq_getElem hl,SCCutsPre.N.cut_raw_geom_aux.route_getElem]
end

section
variable {d t : ℕ} {V : Type} [Fintype V] [DecidableEq V]

def bill (P : DirectedProblem V d) (L : List V) (η : ℝ) (a : Label V) : ℝ :=
  ∑ b ∈ (SCPathCount.labels P.GS L).erase a, Real.exp (-η * hDist a b) * Ttot P.GS d L a b

theorem bill_pos (P : DirectedProblem V d) (L : List V) (η : ℝ) (a : Label V) :
    0 ≤ bill P L η a :=
  sum_nonneg fun b _ => mul_nonneg (Real.exp_pos _).le (Ttot_nonneg L a b)

theorem bill_le {α : Type} {P : DirectedProblem V d} {L : List V} {η B : ℝ}
    (hη : 0 < η) (hB : 0 ≤ B) {n : ℕ} {a : Label V}
    (s : Finset α) (f : α → ℝ) (b : α → Label V) (hi : Set.InjOn b ↑s)
    (hb : ∀ c ∈ s, b c ∈ (SCPathCount.labels P.GS L).erase a ∧
      hDist a (b c) ≤ n ∧ f c ≤ B * Ttot P.GS d L a (b c)) :
    ∑ c ∈ s, f c ≤ B * Real.exp (η * n) * bill P L η a := by
  classical
  let g (l : Label V) := Real.exp (-η * hDist a l) * Ttot P.GS d L a l
  have hsub : s.image b ⊆ (SCPathCount.labels P.GS L).erase a := by
    intro l hl
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hl
    exact (hb c hc).1
  have he : ∑ l ∈ s.image b, g l ≤ bill P L η a :=
    sum_le_sum_of_subset_of_nonneg hsub (fun l _ _ => mul_nonneg (Real.exp_pos _).le (Ttot_nonneg L a l))
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity))
  rw [sum_image hi, mul_sum]
  apply sum_le_sum
  intro c hc
  obtain ⟨_,hn,hf⟩ := hb c hc
  have hex : 1 ≤ Real.exp (η * n) * Real.exp (-η * hDist a (b c)) := by
    rw [← Real.exp_add, Real.one_le_exp_iff, neg_mul]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) hη.le)
  apply hf.trans
  unfold g
  rw [mul_assoc, ← mul_assoc (Real.exp _)]
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Ttot_nonneg L _ _) hex) hB
end


variable {d t : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    {P : DirectedProblem V d} {bb : ℕ → V} {j : ℕ} {u : V}
    {T : Cut V d}

def B (d : ℕ) : ℝ := ((d : ℝ) + 2) * (4 * d)

def hits (P : DirectedProblem V d) (T U : Cut V d) (γ : Wd d) :=
  (insert [] U.S).filter fun δ =>
    δ.length ≤ γ.length ∧ (T.lab γ = U.lab δ ∨ P.GS.Adj (T.lab γ) (U.lab δ))

def meeting (P : DirectedProblem V d) (T U : Cut V d) :=
  ∑ γ ∈ T.S, ((hits P T U γ).card : ℝ) * ((d : ℝ)⁻¹) ^ (2 * γ.length)

private theorem splice (hd : 2 ≤ d) (hT : IsCut P.GS d u (some (bb j)) T)
    (hg : IsGeod d P.GS u T)
    (ha : (j,some u) ∈ SCPathCount.labels P.GS (bbList bb t))
    (b : Label V) (hb : b ∈ SCPathCount.labels P.GS (bbList bb t))
    (y z : V) (hy : img (bbList bb t) b = some y)
    (hz : z ∈ natRoute (bbList bb t) (j,some u) b)
    (hl : 3 ≤ (natRoute (bbList bb t) (j,some u) b).length)
    (U : Cut V d) (hu : Set.InjOn U.lab ↑(insert [] U.S))
    (hp : ∀ δ ∈ insert [] U.S, route d U δ ∈ pl P.GS y (U.lab δ) ∧ z ∉ route d U δ) :
    meeting P T U ≤ B d * Ttot P.GS d (bbList bb t) (j,some u) b := by
  classical
  let L := bbList bb t
  let M := (pl P.GS u y).filter (fun π => π ≠ natRoute L (j,some u) b)
  let f := fun γ : Wd d => ((d : ℝ)⁻¹) ^ (2 * γ.length)
  have h₁ := first (x := u) (leaf ha).2 (labels_fst_lt hb)
  have hbound (γ : Wd d) (hγ : γ ∈ T.S) :
      ((hits P T U γ).card : ℝ) * f γ ≤
        ((d : ℝ) + 2) * ∑ π ∈ M, if charged T π γ then f γ else 0 := by
    have hf : 0 ≤ f γ := by unfold f; positivity
    have hn (π : List V) (_ : π ∈ M) : 0 ≤ if charged T π γ then f γ else 0 :=
      ite_nonneg hf le_rfl
    by_cases h : (hits P T U γ).Nonempty
    · have hc : (hits P T U γ).card ≤ d + 2 := by
        apply le_trans _ ((card_insert_le (T.lab γ) (P.GS.neighborFinset (T.lab γ))).trans ?_)
        · apply card_le_card_of_injOn U.lab
          · intro δ hδ
            exact mem_insert.mpr ((mem_filter.mp hδ).2.2.imp Eq.symm
              (P.GS.mem_neighborFinset _ _).mpr)
          · exact hu.mono (show (↑(hits P T U γ) : Set (Wd d)) ⊆ ↑(insert [] U.S) from
              fun _ h => (mem_filter.mp h).1)
        · rw [SimpleGraph.card_neighborFinset_eq_degree]
          exact Nat.add_le_add_right (P.GS_degree_le _) 1
      obtain ⟨δ,hδ⟩ := h
      obtain ⟨hm,hδ,he⟩ := mem_filter.mp hδ
      obtain ⟨ha',hn'⟩ := arm (P := P) hT hγ
      obtain ⟨hu',hv⟩ := hp δ hm
      obtain ⟨π,hπ,hne,hlt,heq⟩ := Contact.join ha' (pl_reverse hu')
        ((hg γ (mem_union_left _ hγ)).trans (by simp [length_route]))
        (by rw [List.length_reverse,length_route,length_route]; omega) he hn'
        (fun h => hv (List.mem_reverse.mp h)) h₁ hz hl
      apply mul_le_mul (by exact_mod_cast hc) _ hf (by positivity)
      exact le_trans (if_pos (mid_eq hlt heq)).symm.le
        (single_le_sum hn (mem_filter.mpr ⟨hπ,hne⟩ : π ∈ M))
    · rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero,zero_mul]
      exact mul_nonneg (by positivity) (sum_nonneg hn)
  rw [Ttot_of_img (show img L (j,some u) = some u from rfl) hy]
  apply (sum_le_sum hbound).trans
  unfold B
  rw [← mul_sum, sum_comm, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_sum]
  apply sum_le_sum
  intro π _
  rw [← sum_filter]
  exact fixed hd P.GS_degree_le hT π

private theorem side_splice (hd : 2 ≤ d) (hT : IsCut P.GS d u (some (bb j)) T)
    (hg : IsGeod d P.GS u T)
    (ha : (j,some u) ∈ SCPathCount.labels P.GS (bbList bb t))
    {k : ℕ} {y : V} {U : Cut V d}
    (hb : (k,some y) ∈ SCPathCount.labels P.GS (bbList bb t))
    (hU : IsCut P.GS d y (some (bb k)) U) :
    meeting P T U ≤ B d * Ttot P.GS d (bbList bb t) (j,some u) (k,some y) := by
  have hr := first (x := y) (leaf hb).2 (labels_fst_lt ha)
  rw [natRoute_swap] at hr
  apply splice hd hT hg ha _ hb y (bb k) rfl (List.mem_reverse.mp (List.mem_of_getElem? hr))
  · have hpos := List.length_pos_iff.mpr
      (ne_nil_of_head ((seg_head (List.getElem?_eq_some_iff.mp (leaf ha).2).1
        (List.getElem?_eq_some_iff.mp (leaf hb).2).1).trans (leaf ha).2))
    change 3 ≤ ([u] ++ seg (bbList bb t) j k ++ [y]).length
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  · rw [insert_eq_of_mem hU.root_mem]
    exact fun _ hi _ hj => hU.inj hi hj
  · rw [insert_eq_of_mem hU.root_mem]
    exact fun _ h => arm (P := P) hU h

private def point (d : ℕ) (v : V) : Cut V d := ⟨∅,{[]},fun _ => v⟩

private theorem core_splice (hd : 2 ≤ d) (hT : IsCut P.GS d u (some (bb j)) T)
    (hg : IsGeod d P.GS u T)
    (ha : (j,some u) ∈ SCPathCount.labels P.GS (bbList bb t))
    {k : ℕ} (hk : k ≤ t) (hne : bb k ≠ bb j) :
    meeting P T (point d (bb k)) ≤ B d * Ttot P.GS d (bbList bb t) (j,some u) (k,none) := by
  have hkl : k < (bbList bb t).length := by simp [bbList]; omega
  have hb : (k,none) ∈ SCPathCount.labels P.GS (bbList bb t) :=
    mem_union_left _ (mem_image.mpr ⟨k,mem_range.mpr hkl,rfl⟩)
  have h₁ := first (x := u) (leaf ha).2 (labels_fst_lt hb)
  apply splice hd hT hg ha _ hb (bb k) (bb j) _ (List.mem_of_getElem? h₁)
  · change 3 ≤ ([u] ++ seg (bbList bb t) j k ++ []).length
    have hjk : j ≠ k := fun e => hne (e ▸ rfl)
    simp only [List.length_append,List.length_cons,List.length_nil,
      N1LAAux.seg_length (List.getElem?_eq_some_iff.mp (leaf ha).2).1 hkl]
    split <;> omega
  · simp [point]
  · simp only [point,insert_empty_eq,mem_singleton]
    rintro _ rfl
    change [bb k] ∈ pl P.GS (bb k) (bb k) ∧ bb j ∉ [bb k]
    simp [mem_pl,hne.symm]
  · change (bbList bb t)[k]? = some (bb k)
    rw [bbList,List.getElem?_map,List.getElem?_range (by omega)]
    rfl


open SCLevelsN1518
open scoped Classical
variable (hd : 2 ≤ d) (X : Instc d) (w : Word d X.t) (hw : (X.P.bareRun w).isSome)

include hw in
private theorem live (j : ℕ) (hj : j ≤ X.t) :
    trace X w j = some (bbOf X.P w j) := by
  have hp : (X.P.bareRun (SCB25.wordPref w j hj)).isSome :=
    SCStatic.Tr.bareRun_wpre_isSome X.P w hw j hj
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp hp
  rw [← D6.vertex_eq X w hw]
  simp only [trace,D6.vertex,SCB25.bareVtx,dif_pos hj,hbs,Option.map_some]

theorem slot {j : ℕ} {k : Fin d} {v : X.V} (hk : D4.slotRoot X w j k = some v) :
    X.P.slots (D6.vertex X w j) (D6.previous X w j) k = some v := by
  change (X.P.slots (D6.vertex X w j) (D6.previous X w j) k).bind
    (fun y => if y ∈ X.P.S then some y else none) = _ at hk
  obtain ⟨z,hz,h⟩ := Option.bind_eq_some_iff.mp hk
  split at h
  · cases h
    exact hz
  · contradiction

include hw in
private theorem next (j : ℕ) (hj : j < X.t) :
    let l := AH.letterAt w ⟨j,hj⟩
    X.P.slots (D6.vertex X w j) (D6.previous X w j) (l.1 l.2) =
      some (bbOf X.P w (j+1)) := by
  have hp : (X.P.bareRun (SCB25.wordPref w (j+1) hj)).isSome :=
    SCStatic.Tr.bareRun_wpre_isSome X.P w hw (j+1) hj
  obtain ⟨bs,hb⟩ := Option.isSome_iff_exists.mp hp
  have he := hb
  rw [SCB25.wordPref_succ, X.P.bareRun_ext] at he
  obtain ⟨bs₀,hb₀,hs⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨v,hv,_,_,rfl⟩ := X.P.bdc_step hs
  have hpred : D6.previous X w j = bs₀.pred := by
    cases j with
    | zero =>
      rw [SCB25.wordPref_zero] at hb₀
      cases hb₀
      rfl
    | succ j =>
      rw [SCB25.wordPref_succ, X.P.bareRun_ext] at hb₀
      obtain ⟨bs₁,hb₁,hs₁⟩ := Option.bind_eq_some_iff.mp hb₀
      obtain ⟨_,_,_,_,rfl⟩ := X.P.bdc_step hs₁
      rw [D6.previous,if_neg (Nat.succ_ne_zero j)]
      change some (D6.vertex X w j) = some bs₁.cur
      rw [D6.vertex,SCB25.bareVtx,dif_pos (by omega),hb₁]
  rw [hpred,← D6.vertex_eq X w hw]
  simp only [D6.vertex,SCB25.bareVtx,dif_pos hj.le,dif_pos (show j+1 ≤ X.t from hj),hb₀,hb]
  exact hv

include hd hw in
private theorem empty_side (j : ℕ) (hj : j ≤ X.t) (he : D6.sides X w j = ∅) :
    X.P.GS.degree (bbOf X.P w j) ≤ d := by
  by_contra! h
  obtain ⟨k,hk⟩ : ∃ k : Fin d, D6.departure X w j ≠ some k := by
    let a : Fin d := ⟨0,by omega⟩
    by_cases e : D6.departure X w j = some a
    · exact ⟨⟨1,by omega⟩,by simp [e,a]⟩
    · exact ⟨a,e⟩
  cases hs : D4.slotRoot X w j k with
  | none => exact h.not_ge (no_slot X w hw j hj k hs)
  | some v =>
    have hu := slot X w hs
    have hm : k ∈ D6.sides X w j := by
      refine mem_filter.mpr ⟨mem_univ _, ?_,hk,v,hs,(X.P.slot_adj _ _ _ _ hu).2,?_⟩
      · rw [live X w hw j hj]; rfl
      · intro e
        by_cases hn : j < X.t
        · have hz := next X w hw j hn
          rw [← live X w hw _ hn,e] at hz
          exact hk (by rw [D6.departure,AH.slotChron,dif_pos hn,X.P.slot_inj _ _ _ _ _ hz hu])
        · simp [trace,show ¬j+1 ≤ X.t by omega] at e
    exact notMem_empty _ (he ▸ hm)

theorem fill_spec (p : D6.Window d X.t) :
    let j := p.1.val + p.2.2.1.val
    match D6.fill X w p with
    | none => D6.sides X w j = ∅
    | some a => a.1 = j ∧ a.2 ∈ D6.sides X w j := by
  intro j
  cases he : D6.request X w p with
  | some a =>
    simp only [D6.fill,he,Option.orElse]
    unfold D6.request at he
    dsimp only at he
    split at he
    · obtain ⟨k,_,hk⟩ := Option.bind_eq_some_iff.mp he
      split at hk
      · cases hk
        exact ⟨rfl,by assumption⟩
      · contradiction
    · contradiction
  | none =>
    simp only [D6.fill,he,Option.orElse]
    cases h : (List.finRange d).find? (fun k => decide (k ∈ D6.sides X w j)) with
    | none =>
      apply eq_empty_iff_forall_notMem.mpr
      intro k hk
      exact List.find?_eq_none.mp h k (List.mem_finRange k) (decide_eq_true hk)
    | some k =>
      have hh := List.find?_some h
      exact ⟨rfl,of_decide_eq_true hh⟩

include hw in
theorem label (ht : 1 ≤ X.t) {a : D6.Label d} (ha : a.2 ∈ D6.sides X w a.1)
    {v : X.V} (hv : D4.slotRoot X w a.1 a.2 = some v) :
    (a.1,some v) ∈ SCPathCount.labels X.P.GS (bbList (bbOf X.P w) X.t) := by
  let bb := bbOf X.P w
  obtain ⟨ht',_,y,hv',hp,hn⟩ := (mem_filter.mp ha).2
  cases Option.some.inj (hv'.symm.trans hv)
  have hj : a.1 ≤ X.t := by by_contra h; simp [trace,h] at ht'
  have hadj := (chosen_adj X ht w hw a _ hv hj).1
  rw [D6.vertex_eq X w hw] at hadj
  have get (q : ℕ) (hq : q ≤ X.t) : (bbList bb X.t)[q]? = some (bb q) := by
    rw [bbList,List.getElem?_map,List.getElem?_range (by omega)]
    rfl
  refine mem_union_right _ (mem_image.mpr ⟨(a.1,_),mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_range.mpr ?_,mem_univ _⟩,⟨bb a.1,get _ hj,hadj⟩,?_⟩,rfl⟩)
  · simpa [bbList] using Nat.lt_succ_of_le hj
  · rintro (⟨h₁,h₂⟩ | h₂)
    · apply hp
      rw [D6.previous,if_neg (by omega),D6.vertex_eq X w hw]
      exact (get _ (by omega : a.1-1 ≤ X.t)).symm.trans h₂
    · by_cases hq : a.1+1 ≤ X.t
      · exact hn ((live X w hw _ hq).trans ((get _ hq).symm.trans h₂))
      · rw [List.getElem?_eq_none (by simp [bbList]; omega)] at h₂
        contradiction


theorem slot_inj (a c : D6.Label d) {v : X.V}
    (ha : D4.slotRoot X w a.1 a.2 = some v) (hc : D4.slotRoot X w c.1 c.2 = some v)
    (he : a.1 = c.1) : a = c := by
  have hs := slot X w ha
  rw [he] at hs
  exact Prod.ext he (X.P.slot_inj _ _ _ _ _ hs (slot X w hc))

include hw in
theorem side_tree (ht : 1 ≤ X.t) {a : D6.Label d} (ha : a.2 ∈ D6.sides X w a.1)
    {v : X.V} (hv : D4.slotRoot X w a.1 a.2 = some v) (hd : 2 ≤ d) :
    IsCut X.P.GS d v (some (bbOf X.P w a.1)) (D6.tree X w a) ∧
    IsGeod d X.P.GS v (D6.tree X w a) := by
  have h := forward hd X _ v (leaf (label X w hw ht ha hv)).1
  simp only [D6.tree,hv,D6.vertex_eq X w hw]
  exact ⟨h.cut,h.geod⟩

include hw hd in
private theorem marks (ht : 1 ≤ X.t) (η : ℝ) (hη : 0 < η)
    (i : D6.Index d X.t) (hn : 0 < i.len) {a : D6.Label d}
    (ha : a.2 ∈ D6.sides X w a.1) (hl : i.st ≤ a.1) (hr : a.1 ≤ i.st+i.len)
    {v : X.V} (hv : D4.slotRoot X w a.1 a.2 = some v) :
    D6.markSum X w i a ≤ 2 * B d * Real.exp (η * i.len) *
      bill X.P (bbList (bbOf X.P w) X.t) η (a.1,some v) := by
  classical
  let bb := bbOf X.P w
  let L := bbList bb X.t
  let T := D6.tree X w a
  let cs := D6.counterparts X w i a
  let ks := ((Icc (i.st-1) (i.st+i.len)).filter (fun k => k ≤ X.t ∧ a.1 ≤ k+i.len)).erase a.1
  have hT := side_tree X w hw ht ha hv hd
  have hL := label X w hw ht ha hv
  have hj : a.1 ≤ X.t := by simpa [bbList] using labels_fst_lt hL
  have hsplit : D6.markSum X w i a ≤
      (∑ c ∈ cs, meeting X.P T (D6.tree X w c)) + ∑ k ∈ ks, meeting X.P T (point d (bb k)) := by
    unfold D6.markSum meeting
    conv_rhs => lhs; rw [sum_comm]
    conv_rhs => rhs; rw [sum_comm]
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro γ hγ
    rw [← sum_mul, ← sum_mul, ← add_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_add,Nat.cast_le]
    unfold D6.comparisons
    apply Nat.add_le_add_left
    split
    swap
    · exact Nat.zero_le _
    rename_i hp
    obtain ⟨k,hk,he⟩ := mem_image.mp hp
    obtain ⟨hk,hk'⟩ := mem_filter.mp hk
    obtain ⟨hk₁,hk₂⟩ := mem_Icc.mp hk
    rw [D6.vertex_eq X w hw] at he
    have hne : k ≠ a.1 := by
      rintro rfl
      exact hT.1.pre_out _ rfl γ hγ he.symm
    obtain ⟨q,hq,hq'⟩ : ∃ q ∈ ks, T.lab γ = bb q ∨ X.P.GS.Adj (T.lab γ) (bb q) := by
      by_cases hh : a.1 ≤ k+i.len
      · exact ⟨k,mem_erase.mpr ⟨hne,mem_filter.mpr ⟨mem_Icc.mpr ⟨hk₁,hk₂⟩,hk',hh⟩⟩,Or.inl he.symm⟩
      · refine ⟨i.st,mem_erase.mpr ⟨by omega,mem_filter.mpr ⟨mem_Icc.mpr
          ⟨by omega,by omega⟩,by omega,hr⟩⟩,Or.inr ?_⟩
        rw [← he,show i.st = k+1 by omega]
        exact (bbOf_isBackbone X.P w hw).1 k (by omega)
    apply le_trans _ (single_le_sum (f := fun k => (hits X.P T (point d (bb k)) γ).card)
      (fun _ _ => Nat.zero_le _) hq)
    exact card_pos.mpr ⟨[],mem_filter.mpr ⟨mem_insert_self _ _,Nat.zero_le _,hq'⟩⟩
  have hB : 0 ≤ B d := by unfold B; positivity
  apply hsplit.trans
  rw [mul_assoc (2*B d), mul_assoc 2, two_mul, ← mul_assoc]
  apply add_le_add
  · apply bill_le hη hB cs _ (fun c => (c.1,D4.slotRoot X w c.1 c.2))
    · intro c hc e _ he
      obtain ⟨_,_,y,hy,_⟩ := (mem_filter.mp (mem_filter.mp (mem_erase.mp hc).2).2).2
      exact slot_inj X w c e hy ((congrArg Prod.snd he).symm.trans hy) (Prod.mk.inj he).1
    · intro c hc
      obtain ⟨hne,hc⟩ := mem_erase.mp hc
      obtain ⟨hpos,hc⟩ := mem_filter.mp hc
      obtain ⟨hl',hr'⟩ := mem_Ico.mp (mem_product.mp hpos).1
      obtain ⟨_,_,y,hy,_⟩ := (mem_filter.mp hc).2
      simp only [hy]
      have hlabel := label X w hw ht hc hy
      refine ⟨mem_erase.mpr ⟨?_,hlabel⟩,?_,side_splice hd hT.1 hT.2 hL hlabel
        (side_tree X w hw ht hc hy hd).1⟩
      · intro h
        exact hne (slot_inj X w c a hy (hv.trans (congrArg Prod.snd h).symm) (Prod.mk.inj h).1)
      · unfold hDist; dsimp; omega
  · apply bill_le hη hB ks _ (fun k => (k,none))
    · exact fun _ _ _ _ e => congrArg Prod.fst e
    · intro k hk
      obtain ⟨hne,hk⟩ := mem_erase.mp hk
      obtain ⟨hk,hk',ha'⟩ := mem_filter.mp hk
      obtain ⟨hl',hr'⟩ := mem_Icc.mp hk
      refine ⟨mem_erase.mpr ⟨by simp,mem_union_left _ (mem_image.mpr
        ⟨k,mem_range.mpr (by simp [bbList]; omega),rfl⟩)⟩,?_,core_splice hd hT.1 hT.2 hL hk'
          (fun e => hne ((bbOf_isBackbone X.P w hw).2 k a.1 hk' hj e))⟩
      unfold hDist; dsimp; omega


private def byPivot (P : DirectedProblem V d) (L : List V) (η : ℝ) (j : ℕ) : ℝ :=
  ∑ a ∈ (SCPathCount.labels P.GS L).filter (fun a => a.1 = j), bill P L η a

private theorem byPivot_pos (P : DirectedProblem V d) (L : List V) (η : ℝ) (j : ℕ) :
    0 ≤ byPivot P L η j := sum_nonneg fun a _ => bill_pos P L η a

private def base (j : ℕ) :=
  if j ≤ X.t then V0c X.P.GS d (bbOf X.P w j) else 1

private def A (hd : 2 ≤ d) := ((d : ℝ) + 1) * (D0.comparison hd).choose

include hd in
private theorem base_nn (j : ℕ) : 0 ≤ base X w j := by
  unfold base
  split
  · exact V0c_nonneg X.P.GS hd X.P.GS_degree_le _
  · exact zero_le_one

include hw hd in
private theorem one (ht : 1 ≤ X.t) (η : ℝ) (hη : 0 < η) (i : D6.Index d X.t)
    (hi : Idx13.valid i) (hn : 0 < i.len) :
    D6.weight X w i (D6.placed X w i) ≤ A hd * base X w (i.st+i.off) +
      2 * B d * Real.exp (η * i.len) * byPivot X.P (bbList (bbOf X.P w) X.t) η (i.st+i.off) := by
  have h₀ := (D0.comparison hd).choose_spec.1
  have h₁ : 0 ≤ (D0.comparison hd).choose := zero_le_one.trans h₀
  have hB : 0 ≤ B d := by unfold B; positivity
  cases i with
  | inr q => exact (Nat.lt_irrefl 0 hn).elim
  | inl p =>
    let i : D6.Index d X.t := .inl p
    let j := i.st+i.off
    let L := bbList (bbOf X.P w) X.t
    have hs := fill_spec X w p
    change D6.weight X w (.inl p) (D6.fill X w p) ≤
      A hd * base X w j + 2 * B d * Real.exp (η * i.len) * byPivot X.P L η j
    cases he : D6.fill X w p with
    | none =>
      rw [he] at hs
      apply le_add_of_le_of_nonneg _ (mul_nonneg (by positivity) (byPivot_pos ..))
      change 1 ≤ A hd * base X w j
      unfold base A
      split
      · rename_i hj
        exact (charge_deficient hd X _ (empty_side hd X w hw j hj hs)).trans
          (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) h₀)
            (V0c_nonneg X.P.GS hd X.P.GS_degree_le _))
      · rw [mul_one]
        exact one_le_mul_of_one_le_of_one_le (by simp) h₀
    | some a =>
      rw [he] at hs
      obtain ⟨hpos,ha⟩ := hs
      have heq : a.1 = j := hpos
      rw [← hpos] at ha
      obtain ⟨_,_,v,hv,_⟩ := (mem_filter.mp ha).2
      have hlabel := label X w hw ht ha hv
      have hj : a.1 ≤ X.t := by simpa [bbList] using labels_fst_lt hlabel
      simp only [D6.weight,hv]
      apply (min_le_right _ _).trans
      apply add_le_add
      · have hadj := (leaf hlabel).1
        obtain ⟨hh,hg,_⟩ := (SCCutsPre.p4_charge hd).choose_spec.2 X.V X.P.GS X.P.GS_degree_le
        have hneigh := ((D0.comparison hd).choose_spec.2 X.V X.P.GS X.P.GS_degree_le
          _ hh hg).2.2.2.2
        rw [← heq,base,if_pos hj]
        exact (hneigh v _ hadj.symm).trans
          (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left h₁ (by simp))
            (V0c_nonneg X.P.GS hd X.P.GS_degree_le _))
      · have ho : i.off ≤ i.len := Nat.le_of_lt_succ hi.2.2
        exact (marks hd X w hw ht η hη i hn ha ((Nat.le_add_right _ _).trans heq.ge)
          (heq.le.trans (Nat.add_le_add_left ho _)) hv).trans
          (mul_le_mul_of_nonneg_left (single_le_sum (f := bill X.P L η)
            (fun b _ => bill_pos X.P L η b)
            (mem_filter.mpr ⟨hlabel,heq⟩ : (a.1,some v) ∈
            (SCPathCount.labels X.P.GS L).filter (fun b => b.1 = j))) (by positivity))


private theorem count (n o j : ℕ) (hn : 0 < n) :
    ((layer d X.t n o).filter fun i => i.st+i.off = j).card ≤ D0.roles d + 1 := by
  let S := (layer d X.t n o).filter fun i => i.st+i.off = j
  let f : D6.Index d X.t → Fin (D0.roles d + 1)
    | .inl p => p.2.2.2.castSucc
    | .inr _ => Fin.last _
  have hi : Set.InjOn f (S : Set (D6.Index d X.t)) := by
    intro i hi k hk he
    obtain ⟨hi,hj⟩ := mem_filter.mp hi
    obtain ⟨hk,hj'⟩ := mem_filter.mp hk
    obtain ⟨_,hi,ho⟩ := mem_filter.mp hi
    obtain ⟨_,hk,ho'⟩ := mem_filter.mp hk
    apply role_inj i k (by omega) (hi.trans hk.symm) (ho.trans ho'.symm)
    cases i <;> cases k
    · have hv := congrArg Fin.val he
      exact congrArg Sum.inl (Fin.ext hv)
    · exact (hn.ne hk).elim
    · exact (hn.ne hi).elim
    · exact (hn.ne hi).elim
  simpa using (card_le_card_of_injOn f (fun _ _ => mem_univ _) hi)

include hd hw in
theorem scaled_window_price (ht : 1 ≤ X.t) (η : ℝ) (hη : 0 < η) (n o : ℕ) (hn : 0 < n) :
    ((d : ℝ) + 1) * ∑ i ∈ layer d X.t n o, D6.weight X w i (D6.placed X w i) ≤
      D0.coeff3 hd η * Real.exp (η * n) * D0.rowPath hd X.V X.P.GS
        (bbList (bbOf X.P w) X.t) := by
  classical
  let bb := bbOf X.P w
  let L := bbList bb X.t
  let J := range (X.t+2)
  let Z := (D0.uniform_n1 hd).choose X.V X.P.GS L
  let C := (D0.uniform_n1 hd).choose_spec.choose η
  let M := max (A hd) (2 * B d)
  let E := Real.exp (η * n)
  let g := byPivot X.P L η
  have hE : 1 ≤ E := Real.one_le_exp_iff.mpr (by positivity)
  have he : 0 ≤ E := zero_le_one.trans hE
  have ha : 0 ≤ A hd := mul_nonneg (by positivity) (zero_le_one.trans (D0.comparison hd).choose_spec.1)
  have hm : 0 ≤ M := ha.trans (le_max_left _ _)
  have hz : 0 ≤ Z := zero_le_one.trans
    (((D0.uniform_n1 hd).choose_spec.choose_spec.1.choose_spec.choose_spec.2
      X.V X.P.GS X.P.GS_degree_le).1 L)
  have hinj : Set.InjOn bb ↑(range (X.t+1)) := fun i hi j hj =>
    (bbOf_isBackbone X.P w hw).2 i j (Nat.le_of_lt_succ (mem_range.mp hi))
      (Nat.le_of_lt_succ (mem_range.mp hj))
  have hs : ∑ j ∈ J, base X w j ≤ zN5 X.P.GS d L := by
    have ht : L.toFinset = (range (X.t+1)).image bb := by ext u; simp [L,bbList]
    rw [sum_range_succ,add_comm,zN5,ht,sum_image hinj]
    apply add_le_add
    · simp only [base,if_neg (Nat.not_succ_le_self _)]
      exact pcN1a_ge_one X.P.GS hd X.P.GS_degree_le L
    · exact le_of_eq (sum_congr rfl fun j hj => if_pos (Nat.le_of_lt_succ (mem_range.mp hj)))
  have hnod : L.Nodup := by
    apply List.Nodup.map_on _ List.nodup_range
    intro i hi j hj hij
    exact hinj (mem_range.mpr (List.mem_range.mp hi)) (mem_range.mpr (List.mem_range.mp hj)) hij
  have hg : ∑ j ∈ J, g j ≤ C * Z := by
    apply le_trans _ (((D0.uniform_n1 hd).choose_spec.choose_spec.2 η hη).2 X.V X.P.GS L hnod)
    unfold g byPivot
    simp_rw [sum_filter]
    rw [sum_comm]
    change _ ≤ ∑ a ∈ SCPathCount.labels X.P.GS L, bill X.P L η a
    apply sum_le_sum
    intro a _
    rw [sum_ite_eq]
    split
    · exact le_rfl
    · exact bill_pos X.P L η a
  have hz' : 0 ≤ zN5 X.P.GS d L := (sum_nonneg (fun j _ => base_nn hd X w j)).trans hs
  have hsum : ∑ j ∈ J, (base X w j + g j) ≤ max 1 C * D0.rowPath hd X.V X.P.GS L := by
    rw [sum_add_distrib]
    change _ ≤ max 1 C * (zN5 X.P.GS d L + Z)
    rw [mul_add]
    exact add_le_add (hs.trans (le_mul_of_one_le_left hz' (le_max_left _ _)))
      (hg.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hz))
  have hmap (i : D6.Index d X.t) (hi : i ∈ layer d X.t n o) : i.st+i.off ∈ J := by
    have hv := (mem_filter.mp (mem_filter.mp hi).1).2
    apply mem_range.mpr
    cases i with
    | inl p => simp only [Idx13.valid,Idx13.st,Idx13.off] at hv ⊢; omega
    | inr q => exact Nat.lt_succ_of_lt q.1.isLt
  have hc : (D0.copies d : ℝ) * M * max 1 C ≤ D0.coeff3 hd η :=
    mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))
      (zero_le_one.trans (le_max_left _ _))
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc he)
    (add_nonneg hz' hz))
  rw [mul_right_comm _ (max 1 C) E, mul_assoc _ (max 1 C)]
  apply le_trans _ (mul_le_mul_of_nonneg_left hsum (by positivity))
  rw [D0.copies,Nat.cast_mul,Nat.cast_add,Nat.cast_one, mul_assoc, mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← sum_fiberwise_of_maps_to hmap, mul_sum, mul_sum, mul_sum]
  apply sum_le_sum
  intro j _
  have hnn := add_nonneg (base_nn hd X w j) (byPivot_pos X.P L η j)
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (count X n o j hn))
    (mul_nonneg hm (mul_nonneg he hnn)))
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro i hi
  obtain ⟨hin,hj⟩ := mem_filter.mp hi
  obtain ⟨hvalid,hlen,_⟩ := mem_filter.mp hin
  apply (one hd X w hw ht η hη i (mem_filter.mp hvalid).2 (hlen.symm ▸ hn)).trans
  rw [← hj,hlen]
  rw [← mul_assoc, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right
    ((le_max_left _ _).trans (le_mul_of_one_le_right hm hE)) (base_nn hd X w _))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) he)
      (byPivot_pos X.P L η _))

include hd hw in
theorem window_price (ht : 1 ≤ X.t) : WindowPrice hd X w := by
  intro η hη n o hn
  apply le_trans _ (scaled_window_price hd X w hw ht η hη n o hn)
  exact le_mul_of_one_le_left (sum_nonneg fun i _ => weight_nn hd X w i _) (by simp)

end Contact

theorem layer_price {d : ℕ} (hd : 2 ≤ d) (x : Instc d) (ht : 1 ≤ x.t) (w : Word d x.t)
    (hw : (x.P.bareRun w).isSome) : LayerPrice hd x w :=
  price_of_windows hd x ht w hw (Contact.window_price hd x w hw ht)

/-- The directional and positive-span counts both leave a factor d+1
in the N3 budget. -/
theorem scaled_layer_price {d : ℕ} (hd : 2 ≤ d) (x : Instc d) (ht : 1 ≤ x.t) (w : Word d x.t)
    (hw : (x.P.bareRun w).isSome) (η : ℝ) (hη : 0 < η) (n o : ℕ) :
    ((d : ℝ) + 1) * ∑ i ∈ layer d x.t n o, D6.weight x w i (D6.placed x w i) ≤
      D0.coeff3 hd η * Real.exp (η * n) * D0.rowPath hd x.V x.P.GS
        (bbList (bbOf x.P w) x.t) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa only [Nat.cast_zero,mul_zero,Real.exp_zero,mul_one] using
      scaled_directional_price hd x ht w hw η o
  · exact Contact.scaled_window_price hd x w hw ht η hη n o hn

end CritFPTAS.CA1V2J.P15
end
