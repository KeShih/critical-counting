import CritFPTAS.OnlineAcc
import CritFPTAS.OnlineBlk

/-!
# Lemma 2, red first members: at most `#ordinary trials + 2h + e`

`intersection.md` §2. Let `f` be the first member of a block with at least two members, accepted at
its own step (`1 ≤ inc D f`) and red, and `t > f` the second member of its block. At step `t` the
row of `J` on the red accepted indices `R_t` is the unit vector at `f` (`f ∈ R_t`, and no other
member of the block precedes `t`). Either `t` is an ordinary trial (`t ∉ Ex`), or `t ∈ Ex`, or `t`
is not a trial. In the last case `D[t, R_t] = Σ_{b ∈ B_t} a_b D[b, R_t]`, and
`x = Σ_b a_b D[b, R_k] − (D − J)[t, R_k]` lies in `W = row (D − J)[·, R_k] + row J[B_k, R_k]`
(`dim W ≤ 2h`, `rank_blk_cut_le`) and restricts on `R_t` to the unit vector at `f`. For two such
blocks with `t < t'`, `x'` vanishes at `f` (`f ∈ R_{t'}`, different blocks), so these vectors are
independent (triangular): there are at most `2h` of them.
-/

namespace CritFPTAS.Online

open Matrix Finset CritFPTAS.BinMat

variable {k : ℕ}

section Second

variable (blk : Fin k → Option (Fin k))

/-- The other members of the block of `f`. -/
def others (f : Fin k) : Finset (Fin k) := univ.filter (fun i => i ≠ f ∧ blk i = blk f)

/-- The second member of the block of `f` (for a first member of a block of size `≥ 2`). -/
noncomputable def second (f : Fin k) : Fin k :=
  if h : (others blk f).Nonempty then (others blk f).min' h else f

variable {blk}

theorem others_nonempty {f : Fin k} (hf : f ∈ firsts blk) : (others blk f).Nonempty := by
  obtain ⟨-, i, hi, hb⟩ := Finset.mem_filter.1 hf
  exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi, hb⟩⟩

theorem second_mem {f : Fin k} (hf : f ∈ firsts blk) : second blk f ∈ others blk f := by
  unfold second; rw [dif_pos (others_nonempty hf)]; exact Finset.min'_mem _ _

theorem second_ne {f : Fin k} (hf : f ∈ firsts blk) : second blk f ≠ f :=
  (Finset.mem_filter.1 (second_mem hf)).2.1

theorem blk_second {f : Fin k} (hf : f ∈ firsts blk) : blk (second blk f) = blk f :=
  (Finset.mem_filter.1 (second_mem hf)).2.2

theorem first_le {f : Fin k} (hf : f ∈ firsts blk) {i : Fin k} (hi : blk i = blk f) : f ≤ i :=
  (Finset.mem_filter.1 (Finset.mem_filter.1 hf).1).2.2 i hi

theorem lt_second {f : Fin k} (hf : f ∈ firsts blk) : f < second blk f :=
  lt_of_le_of_ne (first_le hf (blk_second hf)) (second_ne hf).symm

theorem eq_of_lt_second {f : Fin k} (hf : f ∈ firsts blk) {i : Fin k} (hi : blk i = blk f)
    (hlt : i < second blk f) : i = f := by
  by_contra hne
  have hmem : i ∈ others blk f := Finset.mem_filter.2 ⟨Finset.mem_univ _, hne, hi⟩
  have := Finset.min'_le (others blk f) i hmem
  unfold second at hlt; rw [dif_pos (others_nonempty hf)] at hlt
  exact absurd this (not_le.2 hlt)

theorem firsts_eq_of_blk {f f' : Fin k} (hf : f ∈ firsts blk) (hf' : f' ∈ firsts blk)
    (h : blk f = blk f') : f = f' :=
  le_antisymm (first_le hf h.symm) (first_le hf' h)

theorem second_injOn : Set.InjOn (second blk) (firsts blk : Set (Fin k)) := by
  intro f hf f' hf' h
  apply firsts_eq_of_blk hf hf'
  rw [← blk_second hf, h, blk_second hf']

theorem isSome_of_firsts {f : Fin k} (hf : f ∈ firsts blk) : (blk f).isSome :=
  (Finset.mem_filter.1 (Finset.mem_filter.1 hf).1).2.1

end Second

open Classical in
theorem card_red_firsts_le {D J : Matrix (Fin k) (Fin k) (ZMod 2)}
    {blk : Fin k → Option (Fin k)} {h : ℕ} (hD : D.IsSymm) (hJ : IsBlk J blk)
    (hrank : (D - J).rank ≤ h) (Ex : Finset (Fin k)) (c : Fin k → Bool) :
    ((firsts blk).filter (fun f : Fin k => 1 ≤ inc D f ∧ c f = true)).card ≤
      (univ.filter (fun j : Fin k => j ∉ Ex ∧ IsTrial D c j)).card + 2 * h + Ex.card := by
  set t := second blk with ht
  set F := (firsts blk).filter (fun f : Fin k => 1 ≤ inc D f ∧ c f = true) with hF
  have hFf : ∀ f ∈ F, f ∈ firsts blk := fun f hf => (Finset.mem_filter.1 hf).1
  set F1 := F.filter (fun f => t f ∉ Ex ∧ IsTrial D c (t f))
  set F2 := F.filter (fun f => t f ∈ Ex)
  set F3 := F.filter (fun f => ¬ IsTrial D c (t f)) with hF3
  have hcover : F ⊆ F1 ∪ F2 ∪ F3 := by
    intro f hf
    by_cases h1 : t f ∈ Ex
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hf, h1⟩))
    · by_cases h2 : IsTrial D c (t f)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hf, h1, h2⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hf, h2⟩)
  have hinjF : ∀ S ⊆ F, Set.InjOn t (S : Set (Fin k)) := fun S hS f hf f' hf' heq =>
    second_injOn (hFf f (hS hf)) (hFf f' (hS hf')) heq
  have c1 : F1.card ≤ (univ.filter (fun j : Fin k => j ∉ Ex ∧ IsTrial D c j)).card :=
    Finset.card_le_card_of_injOn t (fun f hf => by
      have := (Finset.mem_filter.1 hf).2
      simpa using this) (hinjF F1 (Finset.filter_subset _ _))
  have c2 : F2.card ≤ Ex.card :=
    Finset.card_le_card_of_injOn t (fun f hf => (Finset.mem_filter.1 hf).2)
      (hinjF F2 (Finset.filter_subset _ _))
  -- the main bound `#F3 ≤ 2h`
  set E := D - J with hE
  have hDJE : ∀ a b, D a b = J a b + E a b := fun a b => by simp [hE]
  set R := redB D c k with hR
  set B := blueB D c k with hB
  have hRacc : ∀ j : Fin k, redB D c j ⊆ R := fun j =>
    Finset.filter_subset_filter _ (acc_mono' D (le_of_lt j.isLt))
  have hBacc : ∀ j : Fin k, blueB D c j ⊆ B := fun j =>
    Finset.filter_subset_filter _ (acc_mono' D (le_of_lt j.isLt))
  -- a first member of `F` is red and accepted before every later step
  have hred : ∀ f ∈ F, ∀ j : Fin k, f < j → f ∈ redB D c j := by
    intro f hf j hj
    obtain ⟨-, hinc, hcf⟩ := Finset.mem_filter.1 hf
    have hacc : f ∈ acc D (f.val + 1) := (mem_acc_succ_iff hD f).2 hinc
    exact Finset.mem_filter.2 ⟨acc_mono' D (Nat.succ_le_of_lt hj) hacc, hcf⟩
  -- coefficients of the non-trial relations
  have hnt : ∀ f ∈ F3, ∃ α : Fin k → ZMod 2, (∀ b, b ∉ blueB D c (t f) → α b = 0) ∧
      ∀ r ∈ redB D c (t f), ∑ b, α b * D b r = D (t f) r := by
    intro f hf
    have hnot := (Finset.mem_filter.1 hf).2
    unfold IsTrial at hnot
    rw [not_not, Submodule.mem_span_range_iff_exists_fun] at hnot
    obtain ⟨a, ha⟩ := hnot
    refine ⟨fun b => if hb : b ∈ blueB D c (t f) then a ⟨b, hb⟩ else 0, ?_, ?_⟩
    · intro b hb; simp [hb]
    · intro r hr
      have := congrFun ha ⟨r, hr⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
      rw [← this]
      rw [← Finset.sum_subset (Finset.subset_univ (blueB D c (t f)))]
      · rw [← Finset.sum_coe_sort (blueB D c (t f))]
        refine Finset.sum_congr rfl (fun b _ => ?_)
        simp [b.2]
      · intro b _ hb; simp [hb]
  choose! α hα0 hα using hnt
  -- the vectors
  set x : F3 → (R → ZMod 2) := fun f r => ∑ b, α f b * D b r - E (t f) r with hx
  set WE := Submodule.span (ZMod 2) (Set.range (fun i : Fin k => fun r : R => E i r))
  set WJ := Submodule.span (ZMod 2) (Set.range (fun b : B => fun r : R => J b r))
  have hxW : ∀ f : F3, x f ∈ WE ⊔ WJ := by
    intro f
    have hsplit : x f = (∑ b, α f b • (fun r : R => J b r)) +
        ((∑ b, α f b • (fun r : R => E b r)) - (fun r : R => E (t f) r)) := by
      funext r
      simp only [hx, Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [← add_sub_assoc, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [hDJE, mul_add]
    rw [hsplit]
    refine Submodule.add_mem _ (Submodule.mem_sup_right ?_) (Submodule.mem_sup_left ?_)
    · refine Submodule.sum_mem _ (fun b _ => ?_)
      by_cases hb : b ∈ blueB D c (t f)
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨b, hBacc (t f) hb⟩, rfl⟩)
      · rw [hα0 f f.2 b hb, zero_smul]; exact Submodule.zero_mem _
    · refine Submodule.sub_mem _ (Submodule.sum_mem _ (fun b _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩))) (Submodule.subset_span ⟨t f, rfl⟩)
  -- on the red set before `t f`, `x f` is the row of `J`
  have hxJ : ∀ (f : F3) (r : R), (r : Fin k) ∈ redB D c (t f) → x f r = J (t f) r := by
    intro f r hr
    simp only [hx]
    rw [hα f f.2 r hr, hDJE]
    ring
  have hJval : ∀ (f : F3) (g : Fin k), g ∈ F → J (t f) g = if g = f then 1 else 0 := by
    intro f g hg
    have hf1 : (f : Fin k) ∈ firsts blk := hFf f (Finset.mem_filter.1 f.2).1
    have hg1 := hFf g hg
    rw [hJ, blk_second hf1]
    by_cases hgf : g = f
    · subst hgf; rw [if_pos ⟨isSome_of_firsts hf1, rfl⟩, if_pos rfl]
    · rw [if_neg hgf, if_neg]
      rintro ⟨-, hb⟩
      exact hgf (firsts_eq_of_blk hg1 hf1 hb.symm)
  -- independence (triangular in the order of `t`)
  have hli : LinearIndependent (ZMod 2) x := by
    rw [Fintype.linearIndependent_iff]
    intro β hβ
    by_contra hne
    push Not at hne
    obtain ⟨f0, -, hf0⟩ := Finset.exists_min_image (univ.filter (fun f : F3 => β f ≠ 0))
      (fun f => t f) (by
        obtain ⟨f, hf⟩ := hne
        exact ⟨f, Finset.mem_filter.2 ⟨Finset.mem_univ _, hf⟩⟩)
    obtain ⟨f1, hf1, hβ1⟩ : ∃ f1 : F3, f1 ∈ univ.filter (fun f : F3 => β f ≠ 0) ∧ β f1 ≠ 0 := by
      obtain ⟨f, hf⟩ := hne; exact ⟨f, Finset.mem_filter.2 ⟨Finset.mem_univ _, hf⟩, hf⟩
    -- choose the minimizer properly
    obtain ⟨g, hg, hgmin⟩ := Finset.exists_min_image (univ.filter (fun f : F3 => β f ≠ 0))
      (fun f => t f) ⟨f1, hf1⟩
    have hβg : β g ≠ 0 := (Finset.mem_filter.1 hg).2
    have hgF : (g : Fin k) ∈ F := (Finset.mem_filter.1 g.2).1
    have hg1 : (g : Fin k) ∈ firsts blk := hFf g hgF
    have hgR : (g : Fin k) ∈ R := hRacc (t g) (hred g hgF (t g) (lt_second hg1))
    have heval := congrFun hβ ⟨g, hgR⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
    rw [Finset.sum_eq_single g] at heval
    · rw [hxJ g ⟨g, hgR⟩ (hred g hgF (t g) (lt_second hg1)), hJval g g hgF, if_pos rfl,
        mul_one] at heval
      exact hβg heval
    · intro f _ hfg
      by_cases hβf : β f = 0
      · rw [hβf, zero_mul]
      · have hfmem : f ∈ univ.filter (fun f : F3 => β f ≠ 0) :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hβf⟩
        have hle := hgmin f hfmem
        have hne' : t f ≠ t g := by
          intro heq
          apply hfg
          apply Subtype.ext
          exact second_injOn (hFf f (Finset.mem_filter.1 f.2).1) hg1 heq
        have hlt : (g : Fin k) < t f := lt_of_lt_of_le (lt_second hg1) (by
          rcases lt_or_eq_of_le hle with h | h
          · exact le_of_lt h
          · exact absurd h.symm hne')
        rw [hxJ f ⟨g, hgR⟩ (hred g hgF (t f) hlt), hJval f g hgF, if_neg (fun h => hfg
          (Subtype.ext h).symm), mul_zero]
    · intro h; exact absurd (Finset.mem_univ g) h
  -- dimension count
  have hWE : Module.finrank (ZMod 2) WE ≤ h := by
    have : Module.finrank (ZMod 2) WE = (E.submatrix id (Subtype.val : R → Fin k)).rank := by
      rw [Matrix.rank_eq_finrank_span_row]; rfl
    rw [this]
    exact le_trans (Matrix.rank_submatrix_le _ _ _) hrank
  have hWJ : Module.finrank (ZMod 2) WJ ≤ h := by
    have : Module.finrank (ZMod 2) WJ =
        (J.submatrix (Subtype.val : B → Fin k) (Subtype.val : R → Fin k)).rank := by
      rw [Matrix.rank_eq_finrank_span_row]; rfl
    rw [this]
    obtain ⟨-, -, hdet⟩ := acc_spec hD k
    refine rank_blk_cut_le hJ D h hrank (acc D k) hdet B R (Finset.filter_subset _ _)
      (Finset.filter_subset _ _) ?_
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    have e1 : c i = false := (Finset.mem_filter.1 hi1).2
    have e2 : c i = true := (Finset.mem_filter.1 hi2).2
    rw [e1] at e2; exact Bool.noConfusion e2
  have c3 : F3.card ≤ 2 * h := by
    have h1 : Fintype.card F3 = Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range x)) :=
      (finrank_span_eq_card hli).symm
    have h2 : Submodule.span (ZMod 2) (Set.range x) ≤ WE ⊔ WJ :=
      Submodule.span_le.2 (by rintro _ ⟨f, rfl⟩; exact hxW f)
    have h3 := Submodule.finrank_mono h2
    have h4 := Submodule.finrank_add_le_finrank_add_finrank WE WJ
    rw [Fintype.card_coe] at h1
    omega
  have hc := Finset.card_le_card hcover
  have hu1 := Finset.card_union_le (F1 ∪ F2) F3
  have hu2 := Finset.card_union_le F1 F2
  omega

end CritFPTAS.Online
