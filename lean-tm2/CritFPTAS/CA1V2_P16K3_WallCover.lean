import CritFPTAS.CA1V2_P16K3_WallSpan
import CritFPTAS.CA1V2_P16K3_WallMove
import CritFPTAS.CA1V2_P16K3_RunDecay

/-! # A finite union bound for all exposed walls

Cover each paid position and each active word, adding g slots to the right.
Closing a gap of length less than g then costs nothing. D3 needs only the
fresh slots on both sides of the active word. The potential pays the fixed
cost per step, leaving one additional slot per actual continuation.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Spread
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words SC.Phi.N SC.Phi.N.lemmaB_inj_aux
open D2 D3 D4 P3 P3.Coordinates P16
open private P3.Interval.witness from CritFPTAS.CA1V2_P3_Initial
open private InitialWall.near InitialWall.bounds from CritFPTAS.CA1V2_P16K3_WallSpan
open private altAgy.wdeg altAgy.wdeg_items altAgy.degree_sum from CritFPTAS.CA1V2_P16_alt_agy_Replay
open private P4.front P4.back P4.eaten P4.new_list P4.window from CritFPTAS.CA1V2_P4
open private P21.Path.moved from CritFPTAS.CA1V2_P21_Path

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {d t g m : ℕ} {a : Replay d t} {u : Move d} {C : Finset ℕ}

structure Encloses (g : ℕ) (a : Replay d t) (C : Finset ℕ) : Prop where
  word : ∀ v : WWord d, Item.wd v ∈ a.work → Icc v.s (v.e+g) ⊆ C
  wall : ∀ z ∈ a.walls, Icc z.1 (z.2+g) ⊆ C

private theorem spans_cover {U : Finset ℕ} (h : ∀ i ∈ U, Icc i (i+g) ⊆ C)
    {z : D2.Span} (hz : z ∈ spans g t U) : Icc z.1 (z.2+g) ⊆ C := by
  intro j hj
  have ha := P3.mem_spans.mp hz
  have ho := ha.ord
  rw [mem_Icc] at hj
  obtain ⟨_,i,hi,k,hk,h₁,h₂,h₃⟩ := mem_filter.mp
    (ha.fill (mem_Icc.mpr ⟨show z.1 ≤ min j z.2 by omega, min_le_right _ _⟩))
  by_cases hjk : j ≤ k
  · exact h i hi (mem_Icc.mpr ⟨by omega,by omega⟩)
  exact h k hk (mem_Icc.mpr ⟨by omega,by omega⟩)

private theorem init_cover (p : Par) (x : Instc d) (w : Word d x.t)
    {s : Source d x.t} (hs : s ∈ original x) :
    let U := D2.support p.R s
    let C := (insert 0 (insert x.t U)).biUnion fun i => Icc (i-g) (i+2*g)
    Encloses g (beginReplay g p.R (permanents x.P w) s) C ∧
      C.card ≤ (U.card+2) * (3*g+1) := by
  let P := insert 0 (insert x.t (permanents x.P w))
  let U := D2.support p.R s
  let V := insert 0 (insert x.t U)
  let C := V.biUnion fun i => Icc (i-g) (i+2*g)
  have H := InitialWall.bounds p x w s hs
  have hT : ∀ i ∈ U ∪ P, i ≤ x.t := fun i hi =>
    (mem_union.mp hi).elim (H.ub i) (H.pb i)
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro v hv
    change Item.wd v ∈ (spans g x.t (U ∪ P)).map (item p.R s P) at hv
    obtain ⟨z,hz,he⟩ := List.mem_map.mp hv
    unfold item at he
    split at he
    · rename_i hdis
      cases Item.wd.inj he
      change Icc z.1 (z.2+g) ⊆ C
      have ha := P3.mem_spans.mp hz
      intro j hj
      have ho := ha.ord
      rw [mem_Icc] at hj
      obtain ⟨i,hi,k,_,h₁,h₂,h₃,h₄,h₅⟩ :=
        P3.Interval.witness ha hT (mem_Icc.mpr
          ⟨show z.1 ≤ min j z.2 by omega,min_le_right _ _⟩)
      have hu : i ∈ U := (mem_union.mp hi).resolve_right fun h =>
        disjoint_left.mp hdis h (mem_Icc.mpr ⟨h₄,by omega⟩)
      exact mem_biUnion.mpr ⟨i,mem_insert_of_mem (mem_insert_of_mem hu),mem_Icc.mpr ⟨by omega,by omega⟩⟩
    · contradiction
  · intro z hz
    change z ∈ spans g x.t (InitialWall.paidSites g x.t P U) at hz
    refine spans_cover ?_ hz
    intro i hi j hj
    obtain ⟨u,hu,h₁,h₂⟩ := InitialWall.near H hi
    rw [mem_Icc] at hj
    exact mem_biUnion.mpr ⟨u,hu,mem_Icc.mpr ⟨by omega,by omega⟩⟩
  · have hv : V.card ≤ U.card+2 := (card_insert_le ..).trans
      (Nat.add_le_add_right (card_insert_le ..) _)
    exact (card_biUnion_le_card_mul _ _ (3*g+1)
      (fun i _ => by rw [Nat.card_Icc]; omega)).trans (Nat.mul_le_mul_right _ hv)

private def enlarged (g : ℕ) (C : Finset ℕ) (u : Move d) :=
  C ∪ Icc (west u) (u.word.s+g) ∪ Icc u.word.e (east u+g)

private theorem enlarged_card (hd : 2 ≤ d) (hg : 2 ≤ g) (hi : SC.Phi.Inv g a.work)
    (hu : u ∈ moves g a.work) :
    (enlarged g C u).card ≤ C.card + 4 * (g+1) + (u.runs.map D3.Run.len).sum := by
  have h := fee_le hd hg hi hu
  refine (card_union_le _ _).trans ((Nat.add_le_add_right (card_union_le _ _) _).trans ?_)
  rw [Nat.card_Icc,Nat.card_Icc]
  omega

private theorem expanded (ha : Encloses g a C) (hlo : u.left ∈ a.work)
    (hwo : Item.wd u.word ∈ a.work) (hro : u.right ∈ a.work)
    (hle : jLE u.events = true → u.result.lo = u.left.lo)
    (hre : jRE u.events = true → u.result.hi = u.right.hi) :
    Icc u.hull.1 (u.hull.2+g) ⊆ enlarged g C u := by
  intro i hi
  rw [mem_Icc] at hi
  simp only [enlarged,mem_union,mem_Icc]
  have inside : ∀ z ∈ a.work, isOb z = false → z.lo ≤ i → i ≤ z.hi+g → i ∈ C := by
    intro z hz hob hl hr
    cases z with
    | ob => contradiction
    | wd v => exact ha.word v hz (mem_Icc.mpr ⟨hl,hr⟩)
  by_cases hl : i < west u
  · have hh := hi.1
    simp only [west,Move.hull] at hl hh
    split at hl
    · rename_i hj
      simp only [hj,Bool.true_and] at hh
      cases he : isOb u.left
      · simp only [he,Bool.false_eq_true,if_false,hle hj] at hh
        exact Or.inl (Or.inl (inside _ hlo he hh (by omega)))
      · simp only [he,if_true] at hh
        omega
    · rename_i hj
      simp [Bool.eq_false_iff.mpr hj] at hh
      omega
  by_cases hr : east u+g < i
  · have hh := hi.2
    simp only [east,Move.hull] at hr hh
    split at hr
    · rename_i hj
      simp only [hj,Bool.true_and] at hh
      cases he : isOb u.right
      · simp only [he,Bool.false_eq_true,if_false,hre hj] at hh
        exact Or.inl (Or.inl (inside _ hro he (by omega) hh))
      · simp only [he,if_true] at hh
        omega
    · rename_i hj
      simp [Bool.eq_false_iff.mpr hj] at hh
      omega
  by_cases h₁ : i ≤ u.word.s+g
  · exact Or.inl (Or.inr ⟨by omega,h₁⟩)
  by_cases h₂ : u.word.e ≤ i
  · exact Or.inr ⟨h₂,by omega⟩
  exact Or.inl (Or.inl (ha.word _ hwo (mem_Icc.mpr ⟨by omega,by omega⟩)))

private theorem advance_cover (hd : 2 ≤ d) (hg : 2 ≤ g) (hi : SC.Phi.Inv g a.work)
    (hu : u ∈ moves g a.work) (ha : Encloses g a C) (P : Finset ℕ) (j : ℕ) :
    Encloses g (D3.advance g P a u j) (enlarged g C u) := by
  let l : Layer d := ⟨a.work, fun _ _ => 0, []⟩
  have hv : Coordinates.Valid {a.src with centered := ∅} l :=
    ⟨fun _ _ _ _ _ _ => rfl,by simp,by simp [l]⟩
  obtain ⟨hf,_,hy⟩ := Coordinates.move_focus (l := l) hu
  change focus a.work = _ at hf
  obtain ⟨_,_,hleft,hright⟩ := (Coordinates.result_move hd hg hi hv hu).1
  have hw := (focus_spec hf).1
  have hh := expanded ha (u := u) (by rw [hw]; simp) (by rw [hw]; simp)
    (by rw [hw]; simp) hleft hright
  have hsub : C ⊆ enlarged g C u := fun _ hi => mem_union_left _ (mem_union_left _ hi)
  constructor
  · intro v h
    change Item.wd v ∈ u.work at h
    rw [P4.new_list,List.mem_append,List.mem_cons] at h
    by_cases he : u.result = .wd v
    · have hobs := (nw_key hy).1.1
      rw [he] at hobs
      have hl : (jLE u.events && isOb u.left) = false := by
        cases e : jLE u.events
        · simp
        · simp [e,isOb] at hobs
          exact hobs.1
      have hr : (jRE u.events && isOb u.right) = false := by
        cases e : jRE u.events
        · simp
        · simp [e,isOb] at hobs
          exact hobs.2
      simpa only [Move.hull,hl,hr,he,Bool.false_eq_true,if_false,Item.lo,Item.hi] using hh
    · apply Subset.trans _ hsub
      apply ha.word
      rw [P4.window (r := u) hw]
      simp only [List.mem_append]
      tauto
  · intro z hz
    change z ∈ u.walls g t a.walls at hz
    unfold Move.walls at hz
    split at hz
    · refine spans_cover ?_ hz
      intro i h
      obtain ⟨y,hy,hi⟩ := mem_biUnion.mp h
      rw [mem_Icc] at hi
      rcases List.mem_cons.mp (List.mem_toFinset.mp hy) with rfl|hy
      · exact Subset.trans (Icc_subset_Icc hi.1 (Nat.add_le_add_right hi.2 _)) hh
      exact Subset.trans (Icc_subset_Icc hi.1 (Nat.add_le_add_right hi.2 _))
        ((ha.wall y hy).trans hsub)
    · exact (ha.wall z hz).trans hsub


private theorem pot_le {ws : List (Item d)} (hp : ∀ v, Item.wd v ∈ ws → 1 ≤ v.deg) :
    pot ws ≤ 2 * altAgy.wdeg ws := by
  induction ws with
  | nil => simp [pot]
  | cons q qs ih =>
    have h := ih (fun v hv => hp v (List.mem_cons_of_mem _ hv))
    cases q with
    | ob => simpa [pot,Item.free,Item.unf,altAgy.wdeg,words] using h
    | wd v =>
      have hv := hp v List.mem_cons_self
      simp only [pot,Item.free,Item.unf,altAgy.wdeg,words,List.map_cons,List.sum_cons,
        List.filterMap_cons] at h ⊢
      split_ifs <;> omega

private theorem initial_pot (p : Par) (x : Instc d) (w : Word d x.t)
    (hr : 1 ≤ p.R) (hg : 2 ≤ g) {s : Source d x.t} (hs : s ∈ original x) :
    pot (beginReplay g p.R (permanents x.P w) s).work ≤
      2 * P16.altCodex2.degree p.R s := by
  let P := insert 0 (insert x.t (permanents x.P w))
  let zs := spans g x.t (D2.support p.R s ∪ P)
  have hp := InitialWall.bounds p x w s hs
  have hu : ∀ i ∈ D2.support p.R s ∪ P, i ≤ x.t :=
    fun i hi => (mem_union.mp hi).elim (hp.ub i) (hp.pb i)
  have hsep := P3.spans_separated (R := p.R) (s := s) (P := P) hu g
  change pot (zs.map (item p.R s P)) ≤ _
  refine (pot_le ?_).trans (Nat.mul_le_mul_left _ ((altAgy.wdeg_items p.R s P zs).trans
    (altAgy.degree_sum hs _ (hsep.imp fun h => by omega))))
  intro v hv
  obtain ⟨z,hz,he⟩ := List.mem_map.mp hv
  unfold item at he
  split at he
  · rename_i hdis
    cases Item.wd.inj he
    exact P3.free_degree hs hr (by omega) hp.pb hp.zero (P3.mem_spans.mp hz) hdis
  · contradiction

def allowance (g k : ℕ) := (2*k+2)*(3*g+1) + 2*k*(4*(g+1))

private theorem layer_cover (hd : 2 ≤ d) (p : Par) (x : Instc d) (L : Plan d) (w : Word d x.t)
    (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) {a : Replay d x.t} {n : ℕ}
    (ha : a ∈ layer L p x w n) :
    ∃ C, Encloses L.block.g a C ∧
      C.card + pot a.work * (4*(L.block.g+1)) ≤
        allowance L.block.g (P16.altCodex2.degree p.R a.src) + WallRun.time a := by
  induction n generalizing a with
  | zero =>
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ha
    obtain ⟨hc,hf⟩ := init_cover (g := L.block.g) p x w hs
    refine ⟨_,hc,?_⟩
    have h₁ := hf.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right
      (P16.altCodex2.support_le hr hs) _))
    have h₂ := Nat.mul_le_mul_right (4*(L.block.g+1)) (initial_pot p x w hr hg hs)
    exact (Nat.add_le_add h₁ h₂).trans (Nat.le_add_right _ _)
  | succ n ih =>
    rw [layer_succ] at ha
    obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp ha
    unfold reduce at h
    split at h
    · obtain ⟨⟨u,j⟩,hj,rfl⟩ := List.mem_map.mp h
      have hu : u ∈ moves L.block.g b.work := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hj)
      have hi := (layer_valid p x L w hr hg hb).1
      obtain ⟨C,hC,hf⟩ := ih hb
      refine ⟨_,advance_cover hd hg hi hu hC _ _,?_⟩
      have hc := enlarged_card (C := C) hd hg hi hu
      have hp := Nat.mul_le_mul_right (4*(L.block.g+1)) (Nat.succ_le_of_lt (P21.Path.moved hu).2)
      rw [Nat.succ_mul] at hp
      have he : WallRun.time (advance L.block.g (permanents x.P w) b u j) =
          WallRun.time b + (u.runs.map Run.len).sum := by
        simp [WallRun.time,advance,WallRun.hours,Move.record,List.map_map,Function.comp_def,Run.entry]
      rw [he]
      change (enlarged L.block.g C u).card + pot u.work * (4*(L.block.g+1)) ≤
        allowance L.block.g (P16.altCodex2.degree p.R b.src) + _
      omega
    · rw [List.mem_singleton.mp h]
      exact ih hb

/-- One common set covers all work words and all paid spans, including closure
after inserting an arbitrary left stop at a grouped wall (one extra gap). -/
theorem coverage (hd : 2 ≤ d) (p : Par) (x : Instc d) (L : Plan d) (w : Word d x.t)
    (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) {a : Replay d x.t} {n : ℕ}
    (ha : a ∈ layer L p x w n) :
    ∃ C, Encloses L.block.g a C ∧ C.card ≤
      allowance L.block.g (P16.altCodex2.degree p.R a.src) + WallRun.time a := by
  obtain ⟨C,hC,hf⟩ := layer_cover hd p x L w hr hg ha
  exact ⟨C,hC,(Nat.le_add_right _ _).trans hf⟩

theorem wall_width (hd : 2 ≤ d) (p : Par) (x : Instc d) (L : Plan d) (w : Word d x.t)
    (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) {a : Replay d x.t} {n : ℕ}
    (ha : a ∈ layer L p x w n) {lo hi : ℕ} {stop : Bool} {z : D2.Span}
    (hz : z ∈ D4.wallSpans L.block.g a lo hi stop) :
    z.2 + 1 - z.1 ≤ allowance L.block.g (P16.altCodex2.degree p.R a.src) + WallRun.time a + 1 := by
  obtain ⟨C,hC,hf⟩ := coverage hd p x L w hr hg ha
  have hsub : Icc z.1 (z.2+L.block.g) ⊆ C ∪ Icc lo (lo+L.block.g) := by
    unfold D4.wallSpans at hz
    refine spans_cover ?_ hz
    intro i hi'
    have hin : i = lo ∨ ∃ y ∈ a.walls, i ∈ Icc y.1 y.2 := by
      split at hi'
      · rcases mem_insert.mp hi' with rfl|hh
        · exact Or.inl rfl
        obtain ⟨y,hy,hiy⟩ := mem_biUnion.mp hh
        exact Or.inr ⟨y,(List.mem_filter.mp (List.mem_toFinset.mp hy)).1,hiy⟩
      · obtain ⟨y,hy,hiy⟩ := mem_biUnion.mp hi'
        exact Or.inr ⟨y,(List.mem_filter.mp (List.mem_toFinset.mp hy)).1,hiy⟩
    rcases hin with rfl|⟨y,hy,hiy⟩
    · exact subset_union_right
    rw [mem_Icc] at hiy
    exact ((Icc_subset_Icc hiy.1 (Nat.add_le_add_right hiy.2 _)).trans (hC.wall _ hy)).trans
      subset_union_left
  have h := (card_le_card hsub).trans (card_union_le _ _)
  rw [Nat.card_Icc,Nat.card_Icc] at h
  have ho := (P3.mem_spans.mp hz).ord
  omega

end CritFPTAS.CA1V2J.P16.P16K3.Spread
end
