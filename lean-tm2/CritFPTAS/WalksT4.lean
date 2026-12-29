import CritFPTAS.WalksPorts

/-!
# (T4) on graphs (walks.md §1, green.tex `eq:portnorms`)

* `sum_ext_head_le` (Kraft-type bound for the stopped walk): for a live prefix `τ`, the total
  weight of live prefixes extending `τ` whose head is a fixed vertex `v` is at most `π(τ)`.
  This is the "law of total probability" form used: in particular `h_a(v) ≤ 1`.
* `gvec` has entries in `[0,1]`, the failed-arrival vector `fvec` is nonnegative with total mass
  `≤ 1`, and `‖C J g - g‖₁ ≤ 2(d+1)`. With `t4_abstract` this gives (T4).
-/

namespace CritFPTAS
namespace Walks

open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] in
lemma sum_biUnion_le_of_nonneg {ι : Type*} (s : Finset ι) (t : ι → Finset V) (f : V → ℝ)
    (hf : ∀ x, 0 ≤ f x) : ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have h1 := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
    have h0 : 0 ≤ ∑ x ∈ t i ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ => hf x
    linarith

/-- Fresh neighbours of the head of a live prefix. -/
noncomputable def freshNbrs (G : SimpleGraph V) [DecidableRel G.Adj] : List V → Finset V
  | [] => ∅
  | v :: l => (G.neighborFinset v).filter (fun u => u ∉ v :: l)

lemma live_ne_nil {a : V} {l : List V} (h : IsLive G a l) : l ≠ [] := by
  rintro rfl; simp [IsLive] at h

lemma live_cons_fresh {a : V} {τ : List V} (hτ : IsLive G a τ) {u : V}
    (hu : u ∈ freshNbrs G τ) : IsLive G a (u :: τ) := by
  match τ, hτ, hu with
  | [], hτ, _ => exact absurd hτ.1 (by simp)
  | v :: t, ⟨hl, hn, hc⟩, hu =>
    simp only [freshNbrs, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hu
    refine ⟨?_, List.nodup_cons.2 ⟨hu.2, hn⟩, List.IsChain.cons_cons hu.1.symm hc⟩
    rw [List.getLast?_cons_cons]; exact hl

/-- A proper live extension of `τ` passes through `u :: τ` for a fresh `u`. -/
lemma exists_fresh_of_suffix {a : V} {τ l : List V} (hτ : IsLive G a τ) (hl : IsLive G a l)
    (hs : τ <:+ l) (hne : l ≠ τ) : ∃ u ∈ freshNbrs G τ, (u :: τ) <:+ l := by
  obtain ⟨ext, rfl⟩ := hs
  rcases List.eq_nil_or_concat ext with h | ⟨e', u, rfl⟩
  · subst h; exact absurd rfl hne
  · refine ⟨u, ?_, ⟨e', by simp⟩⟩
    have hsuf : (u :: τ) <:+ (e'.concat u ++ τ) := ⟨e', by simp⟩
    have hnd : (u :: τ).Nodup := hl.2.1.sublist hsuf.sublist
    have hch : (u :: τ).IsChain G.Adj := hl.2.2.suffix hsuf
    match τ, hτ, hnd, hch with
    | [], hτ, _, _ => exact absurd hτ.1 (by simp)
    | v :: t, _, hnd, hch =>
      simp only [freshNbrs, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      exact ⟨(List.isChain_cons_cons.1 hch).1.symm, (List.nodup_cons.1 hnd).1⟩

/-- Branching: the one-step extensions carry at most the weight of the prefix. -/
lemma sum_fresh_le {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {a : V} {τ : List V}
    (hτ : IsLive G a τ) : ∑ u ∈ freshNbrs G τ, liveWt d (u :: τ) ≤ liveWt d τ := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  match τ, hτ with
  | [], hτ => exact absurd hτ.1 (by simp)
  | [v], hτ =>
    have hcard : ((freshNbrs G [v]).card : ℝ) ≤ d + 1 := by
      have : (freshNbrs G [v]).card ≤ G.degree v := by
        simp only [freshNbrs]
        exact (Finset.card_filter_le _ _).trans (SimpleGraph.card_neighborFinset_eq_degree G v).le
      exact_mod_cast this.trans (hdeg v)
    simp only [liveWt, List.length_cons, List.length_nil]
    simp only [show ¬ (0 + 1 + 1 ≤ 1) by omega, if_false, le_refl, if_true,
      show 0 + 1 + 1 - 2 = 0 by rfl, pow_zero, mul_one, Finset.sum_const, nsmul_eq_mul]
    rw [mul_inv_le_iff₀ (by positivity)]; simpa using hcard
  | v :: w :: t, hτ =>
    have hvw : G.Adj v w := (List.isChain_cons_cons.1 hτ.2.2).1
    have hcard : ((freshNbrs G (v :: w :: t)).card : ℝ) ≤ d := by
      have h1 : freshNbrs G (v :: w :: t) ⊆ (G.neighborFinset v).erase w := by
        intro u hu
        simp only [freshNbrs, Finset.mem_filter, List.mem_cons, not_or] at hu
        exact Finset.mem_erase.2 ⟨hu.2.2.1, hu.1⟩
      have h2 := Finset.card_le_card h1
      rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).2 hvw),
        SimpleGraph.card_neighborFinset_eq_degree] at h2
      have := hdeg v
      exact_mod_cast (by omega : (freshNbrs G (v :: w :: t)).card ≤ d)
    have hw : ∀ u, liveWt d (u :: v :: w :: t) = liveWt d (v :: w :: t) * (d : ℝ)⁻¹ := by
      intro u
      simp only [liveWt, List.length_cons]
      rw [if_neg (by omega), if_neg (by omega)]
      rw [show t.length + 1 + 1 + 1 - 2 = (t.length + 1 + 1 - 2) + 1 by omega, pow_succ]; ring
    simp only [hw, Finset.sum_const, nsmul_eq_mul]
    have h0 := liveWt_nonneg d (v :: w :: t)
    calc ((freshNbrs G (v :: w :: t)).card : ℝ) * (liveWt d (v :: w :: t) * (d : ℝ)⁻¹)
        ≤ d * (liveWt d (v :: w :: t) * (d : ℝ)⁻¹) := by gcongr
      _ = liveWt d (v :: w :: t) := by field_simp

/-- **Kraft-type bound** (law of total probability for the stopped walk). -/
theorem sum_ext_head_le {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (a v : V) :
    ∀ τ : List V, IsLive G a τ →
      ∑ l ∈ (liveSet G a).filter (fun l => τ <:+ l ∧ l.head? = some v), liveWt d l ≤
        liveWt d τ := by
  suffices H : ∀ k, ∀ τ : List V, IsLive G a τ → Fintype.card V + 1 - τ.length = k →
      ∑ l ∈ (liveSet G a).filter (fun l => τ <:+ l ∧ l.head? = some v), liveWt d l ≤
        liveWt d τ from fun τ hτ => H _ τ hτ rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro τ hτ hk
    by_cases hv : τ.head? = some v
    · -- only τ itself
      have hsub : (liveSet G a).filter (fun l => τ <:+ l ∧ l.head? = some v) ⊆ {τ} := by
        intro l hl
        simp only [Finset.mem_filter, mem_liveSet] at hl
        obtain ⟨hll, hs, hh⟩ := hl
        by_contra hne
        rw [Finset.mem_singleton] at hne
        obtain ⟨ext, rfl⟩ := hs
        have hext : ext ≠ [] := by rintro rfl; exact hne rfl
        have hvτ : v ∈ τ := List.mem_of_mem_head? hv
        have hvext : v ∈ ext := by
          rw [List.head?_append, Option.or_eq_some_iff] at hh
          rcases hh with hh | ⟨hn, _⟩
          · exact List.mem_of_mem_head? hh
          · exact absurd (List.head?_eq_none_iff.1 hn) hext
        exact (List.nodup_append.1 hll.2.1).2.2 v hvext v hvτ rfl
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub
        fun _ _ _ => liveWt_nonneg d _).trans ?_
      rw [Finset.sum_singleton]
    · have hsub : (liveSet G a).filter (fun l => τ <:+ l ∧ l.head? = some v) ⊆
          (freshNbrs G τ).biUnion
            (fun u => (liveSet G a).filter (fun l => (u :: τ) <:+ l ∧ l.head? = some v)) := by
        intro l hl
        simp only [Finset.mem_filter, mem_liveSet] at hl
        obtain ⟨hll, hs, hh⟩ := hl
        have hne : l ≠ τ := by rintro rfl; exact hv hh
        obtain ⟨u, hu, hsu⟩ := exists_fresh_of_suffix hτ hll hs hne
        exact Finset.mem_biUnion.2 ⟨u, hu, Finset.mem_filter.2 ⟨(mem_liveSet G).2 hll, hsu, hh⟩⟩
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub
        fun _ _ _ => liveWt_nonneg d _).trans ?_
      refine (sum_biUnion_le_of_nonneg _ _ _ fun _ => liveWt_nonneg d _).trans ?_
      refine le_trans (Finset.sum_le_sum fun u hu => ?_) (sum_fresh_le hd hdeg hτ)
      have hu' := live_cons_fresh hτ hu
      have hlen : (u :: τ).length ≤ Fintype.card V := hu'.2.1.length_le_card
      exact ih _ (by simp only [List.length_cons] at hlen ⊢; omega) (u :: τ) hu' rfl

lemma suffix_start {a : V} {l : List V} (hl : IsLive G a l) : [a] <:+ l := by
  have hne := live_ne_nil hl
  obtain ⟨l', b, hlb⟩ := (List.eq_nil_or_concat l).resolve_left hne
  have hb : b = a := by
    have := hl.1; rw [hlb, List.concat_eq_append, List.getLast?_append] at this; simpa using this
  exact ⟨l', by rw [hlb, hb, List.concat_eq_append]⟩

/-- `h_a(v) ≤ 1`. -/
lemma visit_le_one {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (a v : V) :
    visit G d a v ≤ 1 := by
  have h := sum_ext_head_le hd hdeg a v [a] ((mem_liveSet G).1 (singleton_live a))
  have hw : liveWt d [a] = 1 := by simp [liveWt]
  rw [hw] at h
  refine le_trans (le_of_eq ?_) h
  unfold visit
  congr 1
  ext l
  simp only [Finset.mem_filter, mem_liveSet]
  exact ⟨fun ⟨hl, hh⟩ => ⟨hl, suffix_start hl, hh⟩, fun ⟨hl, _, hh⟩ => ⟨hl, hh⟩⟩

variable {d : ℕ} (σ : SlotLabel G d) (a : V)

lemma gvec_nonneg (q : V × Fin (d + 1)) : 0 ≤ gvec σ a q :=
  Finset.sum_nonneg fun l _ => mul_nonneg (liveWt_nonneg d l) (by split_ifs <;> norm_num)

lemma gvec_le_visit (q : V × Fin (d + 1)) : gvec σ a q ≤ visit G d a q.1 :=
  Finset.sum_le_sum fun l _ => by
    have := liveWt_nonneg d l
    split_ifs <;> nlinarith

omit [DecidableRel G.Adj] in
lemma sum_head_fiber (L : Finset (List V)) (hL : ∀ l ∈ L, l ≠ []) (F : List V → ℝ) :
    ∑ v, ∑ l ∈ L.filter (fun l => l.head? = some v), F l = ∑ l ∈ L, F l := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl => ?_
  obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil (hL l hl)
  simp [List.head?_cons]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma allowed_count {l : List V} (hl : l ≠ []) :
    ∑ p : Fin (d + 1), (if allowedPort σ l p then (1 : ℝ) else 0) =
      (if l.length ≤ 1 then (d : ℝ) + 1 else d) := by
  match l, hl with
  | [x], _ => simp [allowedPort]
  | v :: u :: t, _ =>
    have : ∀ p, allowedPort σ (v :: u :: t) p ↔ p ≠ σ.slot v u := fun p => Iff.rfl
    simp only [this, List.length_cons, show ¬ (t.length + 1 + 1 ≤ 1) by omega, if_false]
    rw [Finset.sum_boole, Finset.filter_ne' Finset.univ, Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp

lemma dvec_sum (hd : 1 ≤ d) :
    ∑ q, dvec σ a q = ∑ l ∈ liveSet G a, liveWt d l := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  rw [Fintype.sum_prod_type]
  simp only [dvec]
  rw [show (∑ v, ∑ p : Fin (d + 1), ∑ l ∈ (liveSet G a).filter (fun l => l.head? = some v),
      liveWt d l * (if allowedPort σ l p then 1 else 0) / (if l.length ≤ 1 then (d : ℝ) + 1 else d))
      = ∑ v, ∑ l ∈ (liveSet G a).filter (fun l => l.head? = some v),
        ∑ p : Fin (d + 1), liveWt d l * (if allowedPort σ l p then 1 else 0) /
          (if l.length ≤ 1 then (d : ℝ) + 1 else d) from
      Finset.sum_congr rfl fun v _ => Finset.sum_comm]
  rw [sum_head_fiber _ (fun l hl => live_ne_nil ((mem_liveSet G).1 hl))]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hne := live_ne_nil ((mem_liveSet G).1 hl)
  rw [← Finset.sum_div, ← Finset.mul_sum, allowed_count σ hne]
  split_ifs <;> field_simp

omit [DecidableRel G.Adj] in
lemma arrives_count {l : List V} :
    ∑ q : V × Fin (d + 1), (if arrivesAt σ l q then (1 : ℝ) else 0) =
      (if 2 ≤ l.length then 1 else 0) := by
  match l with
  | [] => simp [arrivesAt]
  | [x] => simp [arrivesAt]
  | v :: u :: t =>
    have : ∀ q, arrivesAt σ (v :: u :: t) q ↔ q = (v, σ.slot v u) := by
      intro q; constructor
      · rintro ⟨h1, h2⟩; exact Prod.ext h1.symm h2.symm
      · rintro rfl; exact ⟨rfl, rfl⟩
    simp only [this, List.length_cons, show 2 ≤ t.length + 1 + 1 by omega, if_true]
    rw [Finset.sum_ite_eq']; simp

lemma asucc_sum :
    ∑ q, asucc σ a q = ∑ l ∈ liveSet G a, liveWt d l * (if 2 ≤ l.length then 1 else 0) := by
  simp only [asucc, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← arrives_count σ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs <;> simp

/-- The failed-arrival vector is nonnegative. -/
lemma fvec_nonneg (hd : 1 ≤ d) (p : V × Fin (d + 1)) : 0 ≤ fvec σ a p := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  simp only [fvec, Pi.sub_apply, σ.Jm_mulVec, sub_nonneg]
  -- each arriving list is `p.1 :: tail`, and the tail departs through `jmap p`
  set A := (liveSet G a).filter (fun l => arrivesAt σ l p)
  set F : List V → ℝ := fun l' => liveWt d l' * (if allowedPort σ l' (σ.jmap p).2 then 1 else 0) /
    (if l'.length ≤ 1 then (d : ℝ) + 1 else d)
  have key : ∀ l ∈ A, l.tail ∈ (liveSet G a).filter (fun l' => l'.head? = some (σ.jmap p).1) ∧
      liveWt d l = F l.tail := by
    intro l hl
    simp only [A, Finset.mem_filter, mem_liveSet] at hl
    obtain ⟨hll, harr⟩ := hl
    match l, hll, harr with
    | v :: u :: t, hll, ⟨hv, hs⟩ =>
      have hadj : G.Adj v u := (List.isChain_cons_cons.1 hll.2.2).1
      have hj : σ.jmap p = (u, σ.slot u v) := by
        rw [show p = (v, σ.slot v u) from Prod.ext hv.symm hs.symm]; exact σ.jmap_edge hadj
      have htl : IsLive G a (u :: t) := by
        refine ⟨?_, (List.nodup_cons.1 hll.2.1).2, (List.isChain_cons_cons.1 hll.2.2).2⟩
        have := hll.1; rwa [List.getLast?_cons_cons] at this
      refine ⟨Finset.mem_filter.2 ⟨(mem_liveSet G).2 htl, by simp [hj]⟩, ?_⟩
      simp only [List.tail_cons, F, hj]
      have hallow : allowedPort σ (u :: t) (σ.slot u v) := by
        match t, htl with
        | [], _ => trivial
        | x :: t', htl =>
          show σ.slot u v ≠ σ.slot u x
          intro h
          have hux : G.Adj u x := (List.isChain_cons_cons.1 htl.2.2).1
          have hvx := σ.inj hadj.symm hux h
          subst hvx
          exact (List.nodup_cons.1 hll.2.1).1 (by simp)
      rw [if_pos hallow, mul_one]
      cases t with
      | nil => simp [liveWt]
      | cons x t' =>
        simp only [liveWt, List.length_cons]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        rw [show t'.length + 1 + 1 + 1 - 2 = (t'.length + 1 + 1 - 2) + 1 by omega, pow_succ]
        field_simp
  have hinj : Set.InjOn List.tail (A : Set (List V)) := by
    intro l hl l' hl' h
    simp only [A, Finset.coe_filter, Set.mem_ofPred_eq] at hl hl'
    match l, l', hl, hl' with
    | v :: u :: t, v' :: u' :: t', ⟨_, hv, _⟩, ⟨_, hv', _⟩ =>
      simp only [List.tail_cons] at h
      rw [h, show v = v' from hv.trans hv'.symm]
  calc ∑ l ∈ A, liveWt d l = ∑ l ∈ A, F l.tail := Finset.sum_congr rfl fun l hl => (key l hl).2
    _ = ∑ l' ∈ A.image List.tail, F l' := (Finset.sum_image hinj).symm
    _ ≤ ∑ l' ∈ (liveSet G a).filter (fun l' => l'.head? = some (σ.jmap p).1), F l' := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun l' _ _ => ?_
      · intro l' hl'
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hl'
        exact (key l hl).1
      · have := liveWt_nonneg d l'
        simp only [F]; split_ifs <;> positivity
    _ = dvec σ a (σ.jmap p) := rfl

lemma sum_jmap (f : V × Fin (d + 1) → ℝ) : ∑ p, f (σ.jmap p) = ∑ p, f p :=
  Fintype.sum_equiv (Function.Involutive.toPerm _ σ.jmap_jmap) _ _ (fun _ => rfl)

/-- The failed arrivals have total mass at most one. -/
lemma fvec_sum_le (hd : 1 ≤ d) : ∑ p, fvec σ a p ≤ 1 := by
  simp only [fvec, Pi.sub_apply, σ.Jm_mulVec, Finset.sum_sub_distrib]
  rw [sum_jmap σ (dvec σ a), dvec_sum σ a hd, asucc_sum, ← Finset.sum_sub_distrib]
  have : ∀ l ∈ liveSet G a, liveWt d l - liveWt d l * (if 2 ≤ l.length then 1 else 0) =
      if l = [a] then 1 else 0 := by
    intro l hl
    have hll := (mem_liveSet G).1 hl
    by_cases h2 : 2 ≤ l.length
    · rw [if_pos h2, if_neg (by rintro rfl; simp at h2)]; ring
    · have hl1 : l = [a] := by
        match l, hll, h2 with
        | [] , hll, _ => exact absurd hll.1 (by simp)
        | [x], hll, _ => simpa using hll.1
        | _ :: _ :: _, _, h2 => simp at h2
      subst hl1; simp [liveWt]
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
  split_ifs <;> norm_num

/-! ### `ℓ¹` and `ℓ^∞` facts for `C` and `J` -/

/-- Shorthand for the port operator `C` with `b = 1/d`, `ρ = 1 + 1/d`. -/
noncomputable abbrev Cd (V : Type*) [Fintype V] [DecidableEq V] (d : ℕ) :
    Matrix (V × Fin (d + 1)) (V × Fin (d + 1)) ℝ := Cop (portU V d) (1 / d) (1 + 1 / d)

omit [DecidableRel G.Adj] in
lemma Cd_mulVec_eq (hd : 1 ≤ d) (f : V × Fin (d + 1) → ℝ) (q : V × Fin (d + 1)) :
    (Cd V d *ᵥ f) q = (∑ p' ∈ Finset.univ.erase q.2, f (q.1, p')) / d := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h := Cop_mulVec_port hd f q
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q.2)] at h
  rw [eq_div_iff hd0, mul_comm, h]
  ring

omit [DecidableRel G.Adj] in
lemma Cd_mulVec_nonneg (hd : 1 ≤ d) {f : V × Fin (d + 1) → ℝ} (hf : ∀ q, 0 ≤ f q)
    (q : V × Fin (d + 1)) : 0 ≤ (Cd V d *ᵥ f) q := by
  rw [Cd_mulVec_eq hd]; exact div_nonneg (Finset.sum_nonneg fun _ _ => hf _) (Nat.cast_nonneg _)

omit [DecidableRel G.Adj] in
lemma Cd_mulVec_le_one (hd : 1 ≤ d) {f : V × Fin (d + 1) → ℝ} (hf : ∀ q, f q ≤ 1)
    (q : V × Fin (d + 1)) : (Cd V d *ᵥ f) q ≤ 1 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  rw [Cd_mulVec_eq hd, div_le_one hd0]
  calc ∑ p' ∈ Finset.univ.erase q.2, f (q.1, p') ≤ ∑ _p' ∈ Finset.univ.erase q.2, (1 : ℝ) :=
        Finset.sum_le_sum fun _ _ => hf _
    _ = d := by rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _)]; simp

omit [DecidableRel G.Adj] in
lemma Cd_sum (hd : 1 ≤ d) (f : V × Fin (d + 1) → ℝ) : ∑ q, (Cd V d *ᵥ f) q = ∑ q, f q := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h : ∀ q, (Cd V d *ᵥ f) q = ((∑ p', f (q.1, p')) - f q) / d := by
    intro q; rw [eq_div_iff hd0, mul_comm]; exact Cop_mulVec_port hd f q
  simp only [h, ← Finset.sum_div, Finset.sum_sub_distrib]
  rw [div_eq_iff hd0, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  push_cast; ring

omit [DecidableRel G.Adj] in
lemma svec_nonneg (q : V × Fin (d + 1)) : 0 ≤ svec a q := by
  unfold svec; split_ifs <;> norm_num

omit [DecidableRel G.Adj] in
lemma svec_sum : ∑ q : V × Fin (d + 1), svec a q = d + 1 := by
  simp only [svec, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · simp
  · intro v _ hv; simp [hv]
  · simp

/-- `‖C J g - g‖₁ ≤ 2(d+1)` (green.tex `eq:meanflow`, third assertion). -/
lemma flow_l1 (hd : 1 ≤ d) :
    ∑ q, |((Cd V d * σ.Jm) *ᵥ gvec σ a - gvec σ a) q| ≤ 2 * ((d : ℝ) + 1) := by
  have hmf := mean_flow σ a hd
  have hJs : ∀ q, 0 ≤ (σ.Jm *ᵥ svec a) q := fun q => by
    rw [σ.Jm_mulVec]; exact svec_nonneg a _
  have hCf : ∀ q, 0 ≤ (Cd V d *ᵥ fvec σ a) q := Cd_mulVec_nonneg hd (fvec_nonneg σ a hd)
  have hCJs : ∀ q, 0 ≤ ((Cd V d * σ.Jm) *ᵥ svec a) q := fun q => by
    rw [← Matrix.mulVec_mulVec]; exact Cd_mulVec_nonneg hd hJs q
  have hs0 : ∀ q : V × Fin (d + 1), 0 ≤ svec a q := svec_nonneg a
  have hpt : ∀ q, |((Cd V d * σ.Jm) *ᵥ gvec σ a - gvec σ a) q| ≤
      svec a q + d * (Cd V d *ᵥ fvec σ a) q + 1 / ((d : ℝ) + 1) * ((Cd V d * σ.Jm) *ᵥ svec a) q := by
    intro q
    rw [hmf]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := hCf q; have h2 := hCJs q; have h3 := hs0 q
    have h4 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have h5 : (0 : ℝ) ≤ 1 / ((d : ℝ) + 1) := by positivity
    rw [abs_le]; constructor <;> nlinarith [mul_nonneg h4 h1, mul_nonneg h5 h2]
  refine (Finset.sum_le_sum fun q _ => hpt q).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    svec_sum, Cd_sum hd, ← Matrix.mulVec_mulVec, Cd_sum hd]
  have hJsum : ∑ q, (σ.Jm *ᵥ svec a) q = d + 1 := by
    simp only [σ.Jm_mulVec]; rw [sum_jmap σ (svec a), svec_sum]
  rw [hJsum]
  have hf := fvec_sum_le σ a hd
  have h4 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have : 1 / ((d : ℝ) + 1) * ((d : ℝ) + 1) = 1 := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left hf h4]

/-- **(T4), first assertion, on graphs** (green.tex `eq:portnorms`): uniformly over graphs of
maximum degree `≤ d+1`, slot labellings and starts,
`‖g - J g‖² + ‖(I - U Uᵀ) g‖² ≤ C_d`. -/
theorem t4_graph (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) :
    (gvec σ a - σ.Jm *ᵥ gvec σ a) ⬝ᵥ (gvec σ a - σ.Jm *ᵥ gvec σ a) +
      (gvec σ a - (portU V d * (portU V d)ᵀ) *ᵥ gvec σ a) ⬝ᵥ
        (gvec σ a - (portU V d * (portU V d)ᵀ) *ᵥ gvec σ a) ≤
    let E : ℝ := 2 * ((d : ℝ) + 1); let b : ℝ := 1 / d
    2 * E ^ 2 + 8 * E / (1 - b) + 2 * (2 * (2 * E ^ 2 + 8 * E / (1 - b)) + 4 * E / (1 - b ^ 2)) := by
  have hd1 : 1 ≤ d := by omega
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hg0 := gvec_nonneg σ a
  have hg1 : ∀ q, gvec σ a q ≤ 1 := fun q =>
    (gvec_le_visit σ a q).trans (visit_le_one hd1 hdeg a q.1)
  refine t4_abstract σ.Jm (portU V d) (1 / d) (1 + 1 / d) (by positivity)
    (by rw [div_lt_one (by positivity)]; linarith) rfl σ.Jm_mul_Jm σ.Jm_transpose
    portU_transpose_mul (gvec σ a) (2 * ((d : ℝ) + 1))
    (fun i => abs_le.2 ⟨by linarith [hg0 i], hg1 i⟩) (fun i => ?_) (flow_l1 σ a hd1)
  have hJ0 : ∀ q, 0 ≤ (σ.Jm *ᵥ gvec σ a) q := fun q => by rw [σ.Jm_mulVec]; exact hg0 _
  have hJ1 : ∀ q, (σ.Jm *ᵥ gvec σ a) q ≤ 1 := fun q => by rw [σ.Jm_mulVec]; exact hg1 _
  rw [← Matrix.mulVec_mulVec]
  exact abs_le.2 ⟨by linarith [Cd_mulVec_nonneg hd1 hJ0 i], Cd_mulVec_le_one hd1 hJ1 i⟩

/-- **(T4), second assertion** (upper half): `‖g‖² ≤ (d+1) Σ_v h(v)²`. -/
lemma gvec_sq_le : gvec σ a ⬝ᵥ gvec σ a ≤ ((d : ℝ) + 1) * ∑ v, visit G d a v ^ 2 := by
  simp only [dotProduct, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  calc ∑ p : Fin (d + 1), gvec σ a (v, p) * gvec σ a (v, p)
      ≤ ∑ _p : Fin (d + 1), visit G d a v ^ 2 := Finset.sum_le_sum fun p _ => by
        have h0 := gvec_nonneg σ a (v, p); have h1 := gvec_le_visit σ a (v, p)
        rw [sq]; exact mul_le_mul h1 h1 h0 (visit_nonneg G d a v)
    _ = ((d : ℝ) + 1) * visit G d a v ^ 2 := by simp

/-- Port sums: `Σ_p g(v,p) ≥ d h(v)`. -/
lemma gvec_port_sum_ge (_hd : 1 ≤ d) (v : V) :
    (d : ℝ) * visit G d a v ≤ ∑ p : Fin (d + 1), gvec σ a (v, p) := by
  simp only [gvec, visit]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun l hl => ?_
  have hne := live_ne_nil ((mem_liveSet G).1 (Finset.mem_filter.1 hl).1)
  rw [← Finset.mul_sum, allowed_count σ hne, mul_comm]
  have := liveWt_nonneg d l
  split_ifs <;> nlinarith

/-- **(T4), second assertion** (lower half): `(d²/(d+1)) Σ_v h(v)² ≤ ‖g‖²`. -/
lemma gvec_sq_ge (hd : 1 ≤ d) :
    (d : ℝ) ^ 2 / ((d : ℝ) + 1) * ∑ v, visit G d a v ^ 2 ≤ gvec σ a ⬝ᵥ gvec σ a := by
  simp only [dotProduct, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have h1 := gvec_port_sum_ge σ a hd v
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (d + 1)))
    (fun _ => (1 : ℝ)) (fun p => gvec σ a (v, p))
  simp only [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    one_pow, mul_one] at hCS
  have hv0 := visit_nonneg G d a v
  have hd0 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hd0]
  have h2 : ((d : ℝ) * visit G d a v) ^ 2 ≤ (∑ p : Fin (d + 1), gvec σ a (v, p)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  push_cast at hCS
  have : ∑ p : Fin (d + 1), gvec σ a (v, p) * gvec σ a (v, p) =
      ∑ p : Fin (d + 1), gvec σ a (v, p) ^ 2 := Finset.sum_congr rfl fun p _ => (sq _).symm
  rw [this]; nlinarith

end Walks
end CritFPTAS
