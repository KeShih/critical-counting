import CritFPTAS.CA1V2_P16K3_ArrowSpineLoad
import CritFPTAS.CA1V2_P16K3_ETilt
import CritFPTAS.CA1V2_P16K3_PredSqDist

/-! Time labels on an optional spine.

The gap count recovers the first stretch pivot. For a time load touched
only through an arrow target we mark its receiver instead. The remaining
marks lie in the local padded interval or the terminal window.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Arrow
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open P16K P16K.P3acx P16K2Skeptic.DartCX ArrowForest P7K
open scoped Classical
open private NormCX.PredSq.time_bound from CritFPTAS.CA1V2_P16K3_PredSqDist
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 4096

variable {d t m : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
  {c : List (Part d x.t)} {I : Part d x.t} {q : D4.Inc d}

/-- No additional label is needed for the first stretch pivot. -/
def firstPivot (j G : ℕ) : Option ℕ := if G = 0 then none else some (j - G)

theorem head_of_strict (J : IRec d) (hs : ∀ i ∈ J.strPiv, i < J.tmark) :
    J.strPiv.head? = firstPivot J.tmark J.Gst := by
  unfold firstPivot IRec.Gst
  by_cases hn : J.strPiv = []
  · rw [hn]; rfl
  obtain ⟨a,ha⟩ : ∃ a, ∃ ys, J.strPiv = a :: ys := by
    cases he : J.strPiv
    · contradiction
    · exact ⟨_,_,rfl⟩
  let ys := Classical.choose ha
  have he : J.strPiv = a :: ys := Classical.choose_spec ha
  rw [he]
  have ha := hs a (by rw [he]; exact List.mem_cons_self)
  change some a = if J.tmark - a = 0 then none else some (J.tmark - (J.tmark - a))
  rw [if_neg (by omega),show J.tmark - (J.tmark - a) = a by omega]

theorem head_of_free (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {idx : P21.Path.Index d x.t} (hF : FreeIso L p x idx I) :
    I.recd.base.strPiv.head? = firstPivot I.recd.base.tmark I.recd.base.Gst := by
  apply head_of_strict
  obtain ⟨B,v,-,-,-,-,-,-,-,-,-,hp,ht,-,-,-,ho⟩ := free_one_part hd hr hg hF
  rw [hp, ht]
  exact fun i hi => (List.pairwise_append.mp ho).2.2 i hi _ List.mem_cons_self

/-- Time sites charged to the local record, plus the pivot for possible
incoming declarations. Remote targets are deliberately excluded. -/
def TimeHit (L : Plan d) (i : Fin (t+1)) (u : CanonPart d t) : Prop :=
  i.val = min t u.core.recd.base.term.s ∨
  i.val ∈ u.core.recd.base.pad L.block.toV1 ∨
  i.val ∈ u.core.recd.base.wins ∨
  i.val = u.core.recd.base.tmark

theorem Context.time_hit (hc : Context L p x w c) (ho : isOpt L p x c)
    {B : Finset (CanonPart d x.t)} (hb : Cluster.Closed adj (records L p c) B)
    (i : Fin (x.t+1)) {u : CanonPart d x.t} (hu : u ∈ B)
    (hi : Sum.inl i ∈ extended L x u) :
    ∃ v ∈ B, TimeHit L i v := by
  have hi' : i ∈ sites L u := by
    simpa [extended,sites',sites] using hi
  rcases mem_insert.mp hi' with he|hm
  · exact ⟨u,hu,.inl (congrArg Fin.val he)⟩
  rcases mem_union.mp (mem_filter.mp hm).2 with h|h
  · rcases mem_union.mp h with h|h
    · exact ⟨u,hu,.inr (.inl h)⟩
    · exact ⟨u,hu,.inr (.inr (.inl h))⟩
  obtain ⟨v,hv⟩ := hc.parent_exists ho hb ⟨u,hu⟩
  change i.val ∈ (node u).2 at h
  rcases hv with ⟨hn,_⟩|⟨he,_⟩
  · change (node u).2 = ∅ at hn
    rw [hn] at h
    cases h
  · change (node u).2 = {(node v.val).1} at he
    rw [he,mem_singleton] at h
    exact ⟨v.val,v.property,.inr (.inr (.inr h))⟩

theorem Context.terminal_window (hc : Context L p x w c) (ho : isOpt L p x c)
    (hI : I ∈ c) (hq : Terminal I.recd q) {i : ℕ} (hi : i ∈ I.recd.base.wins) :
    I.recd.base.tmark < i ∧ i ≤ I.recd.base.tmark + (q.1.alt.map Prod.fst).getD 0 := by
  obtain ⟨r,hr,hi⟩ := mem_wins hi
  rw [← S3w.rows_fst (hc.wf _ hI).1] at hr
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hr
  obtain ⟨front,hf,z,hr,z₀,hz₀,hs⟩ :=
    split_rows (hc.decorate (List.ne_nil_of_mem hI)) hI (ho _ hI).1
  have he : y = q := by
    have hm := hy
    rw [hr] at hm
    rcases List.mem_append.mp hm with h|h
    · unfold D4.stopMenus at hf
      obtain ⟨ij,-,hy'⟩ := P7.component_mem hf h
      have hn := (S3w.stopped_facts hy').2.2.2.2.1
      simp [RowD.suppWin,hn] at hi
    obtain rfl := List.mem_singleton.mp h
    exact (hc.unique_terminal ho hI).unique
      ⟨hy,by rw [hs.ch]; exact (S2w.atSlot_facts hz₀).2.2⟩ hq
  rw [he, RowD.suppWin, (hc.terminal_shape ho hI hq).1] at hi
  cases ha : q.1.alt with
  | none => simp [ha] at hi
  | some a =>
    rw [ha] at hi
    exact mem_Icc.mp hi

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)

local notation "L₀" => (plan hd Q ε h)

/-- A hit is within the larger of the padded-profile bound and the
positive length of the sole terminal window. -/
theorem Context.hit_radius (hc : Context L₀ p x w c) (ho : isOpt L₀ p x c)
    (hr : 1 ≤ p.R) (hI : I ∈ c) (hq : Terminal I.recd q)
    {idx : P21.Path.Index d x.t} (hF : FreeIso L₀ p x idx I)
    (j : Fin x.t) (hj : I.recd.base.tmark = j.val)
    (i : Fin (x.t+1)) (hi : TimeHit L₀ i (canonPart L₀ p I)) :
    max (i.val - j.val) (j.val - i.val) ≤
      max (ETilt.pad hd ε I.recd.base) ((q.1.alt.map Prod.fst).getD 0) := by
  have hpad (hk : i.val = min x.t I.recd.base.term.s ∨
      i.val ∈ I.recd.base.pad (L₀).block.toV1) :
      max (i.val - j.val) (j.val - i.val) ≤ ETilt.pad hd ε I.recd.base :=
    NormCX.PredSq.time_bound hd Q ε h p x hr hF j hj i hk
  rcases hi with hi|hi|hi|hi
  · exact (hpad (.inl hi)).trans (le_max_left ..)
  · exact (hpad (.inr hi)).trans (le_max_left ..)
  · have hw := hc.terminal_window ho hI hq hi
    rw [hj] at hw
    exact le_trans (by omega) (le_max_right ..)
  · change i.val = I.recd.base.tmark at hi
    rw [hi,hj,Nat.sub_self,max_self]
    exact Nat.zero_le _

/-- Mark the local time hit on the first record of the ordered spine. -/
theorem psiLoad_time_spines
    (p : Par) (x : Instc d) (word : Word d x.t)
    (D : Finset (CanonPart d x.t)) (G : Finset (Finset (CanonPart d x.t)))
    (R : CanonPart d x.t → CanonPart d x.t → Prop)
    (v a : CanonPart d x.t → ℝ) (q : ℝ)
    (hG : ∀ B ∈ G, ∃ c, Context L₀ p x word c ∧ isOpt L₀ p x c ∧
      Cluster.Closed adj (records L₀ p c) B ∧ Cluster.Linked adj B)
    (hR : ∀ B ∈ G, ∀ u ∈ B, ∀ z ∈ B, Parent u z → Scalar u → R u z)
    (hv : ∀ u, 0 ≤ v u) (hq : 1 ≤ q)
    (hload : ∀ y, ∑ u ∈ D.filter (fun u => R u y),
      (v u * q ^ (Finset.card (sites L₀ u))) * Real.exp (a u) ≤ a y)
    (hD : ∀ B ∈ G, B ⊆ D) (i : Fin (x.t+1)) :
    psiLoad hd Q ε h x G v q (.inl i) ≤
      ∑ k ∈ range D.card, ∑ r : Fin (k+1),
        ∑ u ∈ menu D (TimeHit L₀ i) (Spine G) k r,
          ∏ j, (v (u j) * q ^ (sites L₀ (u j)).card) * Real.exp (a (u j)) := by
  refine (psiLoad_le hd Q ε h x G v q hv hq (.inl i)).trans ?_
  let b := fun u => v u * q ^ (Finset.card (sites L₀ u))
  have hw (u : CanonPart d x.t) : 0 ≤ b u :=
    mul_nonneg (hv u) (pow_nonneg (zero_le_one.trans hq) _)
  have hsp := spine_sum (L := L₀) (p := p) (x := x) (word := word)
    D G R b a (TimeHit L₀ i) hG hR (fun u _ => hw u) hload hD
  refine le_trans ?_ hsp
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun B _ _ => prod_nonneg fun u _ => hw u)
  intro B hB
  obtain ⟨hB,u,hu,hi⟩ := mem_filter.mp hB
  obtain ⟨c,hc,ho,hb,-⟩ := hG B hB
  exact mem_filter.mpr ⟨hB,hc.time_hit ho hb i hu hi⟩

/-- A hard time window, used when the profile is fixed before summation. -/
def band (R : ℕ) {n m : ℕ} (i : Fin n) (j : Fin m) : ℝ :=
  if max (i.val - j.val) (j.val - i.val) ≤ R then 1 else 0

theorem band_sum (R m : ℕ) {n : ℕ} (i : Fin n) :
    ∑ j : Fin m, band R i j ≤ 2 * (R : ℝ) + 1 := by
  let S := univ.filter (fun j : Fin m => max (i.val - j.val) (j.val - i.val) ≤ R)
  have hsub : S.image Fin.val ⊆ Icc (i.val - R) (i.val + R) := by
    intro a ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
    have hh := (mem_filter.mp hj).2
    exact mem_Icc.mpr (by omega)
  have hc : S.card ≤ 2 * R + 1 := by
    have he := card_le_card hsub
    rw [card_image_of_injective _ Fin.val_injective,Nat.card_Icc] at he
    omega
  unfold band
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast hc

theorem band_sq (R n : ℕ) {m : ℕ} (W : Fin m → ℝ) (hW : ∀ j, 0 ≤ W j) :
    ∑ i : Fin n, (∑ j, band R i j * W j) ^ 2 ≤
      (2 * (R : ℝ) + 1) ^ 2 * ∑ j, W j ^ 2 := by
  have ha : 0 ≤ 2 * (R : ℝ) + 1 := by positivity
  rw [sq (2 * (R : ℝ) + 1)]
  refine schur_sq_sum_le (band R) W ha ha ?_ hW (band_sum R m) ?_
  · intro i j
    unfold band
    split <;> simp
  · intro j
    have he (i : Fin n) : band R i j = band R j i := by unfold band; rw [max_comm]
    simp_rw [he]
    exact band_sum R n j

end CritFPTAS.CA1V2J.P16.P16K3.Arrow
