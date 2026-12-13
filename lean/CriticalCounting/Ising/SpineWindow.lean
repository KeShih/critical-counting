import CriticalCounting.Ising.Device.Candidates
import CriticalCounting.Ising.SpineGram
import CriticalCounting.Ising.SpineKernel

/-!
# A concrete preorder cut of the Ising candidate forest

We work directly with AncestorMask.rows and CycleForest. There is NO assumption
that the site list has no repetitions, or that a particular dart ordering was
used. The selected occurrence is specified by its preorder index q, not by a
vertex label. A skip contributes its site; a cons does not close the site and
therefore does not contribute the launch label at that occurrence. Earlier
occurrences carrying the same label are not erased.

For every unmasked candidate and each genuine preorder index, tree_spec
partitions the actual tree rows into a subtree and its exterior, and computes
the precise forbidden set. obs_split applies the result directly to Device.obs.
obs_trace changes to a spine trace on its positive support if the decoder
identifies the payloads and the computed strict prefixes.

This is a statement about observations, not probabilities. No identification
of a path-thinned law with Device.retφ is made here.

Integration notes (review). Scope (review). This module concerns observations only. It gives the exact preorder-cut structure of the ancestor masks on the actual `AncestorMask.treeRows` of a `Device.candidates` element, for an arbitrary `ord`: repeated entries and same-site children are allowed, and `IsOrientation` is not used. `tree_spec` proves that `treeSlice` yields outer ∪ inner, with inner rows owned and targeted inside [q, stop), outer rows owned outside, and one label set D targeting every owner in the window. D is the ancestors' root labels together with the labels of site occurrences closed (`.skip`) before the path child's launch occurrence; the launch occurrence itself is excluded, and earlier occurrences of the same label are included. The statement does not say that [q, stop) is the subtree of the q-th cycle or that `inner` is that cycle's `node`; this holds by the definition of `select`, and a lemma will be needed by the decoder. By `Outside.targets` at k = q, D equals the labels of outer rows whose interval contains q, so D is determined by the exterior. `obs_split` factors only the mask part of `Device.obs` as mask(outer)·mask(P∪C)·avoid(D,P)·avoid(D,C). The sign and `Device.ratioW` are carried unsplit, and no exterior, prefix or suffix factorization of the edge ratios is given. `obs_trace` is a conditional rewrite: the hypothesis `denied = blocked bs u z` on positive weight is the decoder obligation, not a consequence. No `Layer` is built from the graph, no `Spine.Cut` is instantiated, and no proposal law, normalization, Tape 2, row oracle (`SpineScalar.Sound`), list-valued reader or cost bound is provided. This formalizes the combinatorial check behind Eq. (4) of the IsingSpine route ('only strict-prefix avoidance remains across the cut').

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-window/fixed (sha256 7e9e69c8...); rechecked here.
-/

noncomputable section
open Finset
namespace CriticalCounting.Ising.Spine.Window
set_option linter.unusedSectionVars false
open CriticalCounting.Ising.AncestorMask
open CriticalCounting.Ising.Spine.Exterior

variable {A U : Type} [DecidableEq A] {s t : ℕ}
variable {X Y I : Finset (Row A)} {D D' : Finset A}

/-- Every internal owner and every potentially tested owner stays in [s,t). -/
def Inside (s t : ℕ) (I : Finset (Row A)) : Prop :=
  ∀ r ∈ I, s ≤ r.owner ∧ r.owner < t ∧ s ≤ r.lo ∧ r.hi ≤ t

/-- At each inside owner k, the labels tested by the exterior are precisely D.
This does not assume that the exterior itself is safe. -/
structure Outside (s t : ℕ) (X : Finset (Row A)) (D : Finset A) : Prop where
  owner : ∀ r ∈ X, r.owner < s ∨ t ≤ r.owner
  targets : ∀ k, s ≤ k → k < t → ∀ v, v ∈ D ↔
    ∃ r ∈ X, r.lo ≤ k ∧ k < r.hi ∧ r.label = v

lemma Outside.union (hX : Outside s t X D) (hY : Outside s t Y D') :
    Outside s t (X ∪ Y) (D ∪ D') := by
  constructor
  · intro r hr
    exact (mem_union.mp hr).elim (hX.owner r) (hY.owner r)
  · intro k h₁ h₂ v
    rw [mem_union, hX.targets k h₁ h₂ v, hY.targets k h₁ h₂ v]
    constructor
    · rintro (⟨r, hr, h⟩ | ⟨r, hr, h⟩)
      · exact ⟨r, mem_union_left _ hr, h⟩
      · exact ⟨r, mem_union_right _ hr, h⟩
    · rintro ⟨r, hr, h⟩
      exact (mem_union.mp hr).elim (fun hx => Or.inl ⟨r,hx,h⟩)
        (fun hy => Or.inr ⟨r,hy,h⟩)

/-- This also covers the degenerate empty interval [s,s). -/
lemma inside_empty (h : Inside s s I) : I = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro r hr
  obtain ⟨h₁,h₂,_⟩ := h r hr
  exact (not_lt_of_ge h₁) h₂

/-- The exact cross-mask, without any disjointness hypothesis on site labels. -/
theorem safe_cut (hX : Outside s t X D) (hI : Inside s t I) :
    Safe (X ∪ I) ↔ Safe X ∧ Safe I ∧ Disjoint D (I.image Row.label) := by
  constructor
  · intro h
    refine ⟨fun a ha b hb => h a (mem_union_left _ ha) b (mem_union_left _ hb),
      fun a ha b hb => h a (mem_union_right _ ha) b (mem_union_right _ hb), ?_⟩
    apply Finset.disjoint_left.mpr
    intro v hv hvI
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hvI
    obtain ⟨hl, hr, _⟩ := hI b hb
    obtain ⟨a, ha, hlo, hhi, he⟩ := (hX.targets b.owner hl hr b.label).mp hv
    exact h a (mem_union_left _ ha) b (mem_union_right _ hb) hlo hhi he
  · rintro ⟨hx,hi,hd⟩ a ha b hb hlo hhi
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
    · exact hx a ha b hb hlo hhi
    · intro he
      obtain ⟨hl, hr, _⟩ := hI b hb
      have hv : b.label ∈ D := (hX.targets b.owner hl hr b.label).mpr ⟨a,ha,hlo,hhi,he⟩
      exact Finset.disjoint_left.mp hd hv (mem_image_of_mem _ hb)
    · obtain ⟨_,_,hl,hr⟩ := hI a ha
      have := hX.owner b hb
      omega
    · exact hi a ha b hb hlo hhi


lemma outside_empty : Outside (A := A) s t ∅ ∅ := by
  constructor <;> simp

lemma Outside.prepend (h : Outside s t X D) (r : Row A)
    (ho : r.owner < s) (hl : r.lo ≤ s) (hu : t ≤ r.hi) :
    Outside s t (insert r X) (insert r.label D) := by
  have h1 : Outside s t {r} {r.label} := by
    constructor
    · intro a ha
      rw [mem_singleton.mp ha]
      exact Or.inl ho
    · intro k hsk hkt v
      simp [hl.trans hsk, hkt.trans_le hu, eq_comm]
  simpa only [Finset.singleton_union] using h1.union h

/-- A complete child lies wholly before the focused subtree. -/
lemma outside_earlier {p m : ℕ} (h : Bounds p (p+1) m X)
    (hp : p < m) (hm : m ≤ s) : Outside s t X ∅ := by
  constructor
  · intro r hr
    have := h r hr
    omega
  · intro k hk _ v
    constructor
    · intro hv
      exact (notMem_empty _ hv).elim
    · rintro ⟨r,hr,_,hu,_⟩
      have := h r hr
      omega

/-- A remaining sibling forest may still contain rows owned by the parent;
its tests start after the focused subtree, even on the same launch site. -/
lemma outside_later {p c m : ℕ} (h : Bounds p c m X)
    (hp : p < s) (hc : t ≤ c) : Outside s t X ∅ := by
  constructor
  · intro r hr
    have := h r hr
    omega
  · intro k _ hk v
    constructor
    · intro hv
      exact (notMem_empty _ hv).elim
    · rintro ⟨r,hr,hl,_,_⟩
      have := h r hr
      omega

lemma inside_of_bounds (h : Bounds s (s+1) t I) (hlt : s < t) :
    Inside s t I := by
  intro r hr
  have := h r hr
  omega

structure Slice (A : Type) where
  stop : ℕ
  outer : Finset (Row A)
  inner : Finset (Row A)
  denied : Finset A

def Slice.prepend (B : Slice A) (r : Row A) : Slice A :=
  ⟨B.stop, insert r B.outer, B.inner, insert r.label B.denied⟩

def Slice.adjoin (B : Slice A) (Y : Finset (Row A)) : Slice A :=
  ⟨B.stop, B.outer ∪ Y, B.inner, B.denied⟩

structure Correct (q : ℕ) (R : Finset (Row A)) (B : Slice A) : Prop where
  progress : q < B.stop
  parts : R = B.outer ∪ B.inner
  exterior : Outside q B.stop B.outer B.denied
  interior : Inside q B.stop B.inner

variable {q : ℕ} {R : Finset (Row A)} {B : Slice A}

lemma Correct.prepend (h : Correct q R B) (r : Row A) (ho : r.owner < q)
    (hl : r.lo ≤ q) (hu : B.stop ≤ r.hi) :
    Correct q (insert r R) (B.prepend r) := by
  refine ⟨h.progress, ?_, h.exterior.prepend r ho hl hu, h.interior⟩
  simp only [Slice.prepend, h.parts, Finset.insert_union]

lemma Correct.adjoin (h : Correct q R B) (hy : Outside q B.stop Y ∅) :
    Correct q (R ∪ Y) (B.adjoin Y) := by
  have he := h.exterior.union hy
  rw [union_empty] at he
  refine ⟨h.progress, ?_, he, h.interior⟩
  simp only [Slice.adjoin, h.parts]
  exact Finset.union_right_comm _ _ _

variable {E : Type} (ord : A → Finset E → List A)

/-- Actual opening row and all subsequent rows of one launched child. -/
def node (v : A) (c : ℕ) (C : Finset E) (K : CycleForest E) : Finset (Row A) :=
  insert ⟨v, c, c+1, c+1+K.size⟩ (rows ord c (c+1) (ord v C) K)

lemma node_bounds (v : A) (c : ℕ) (C : Finset E) (K : CycleForest E) :
    Bounds c (c+1) (c+1+K.size) (node ord v c C K) :=
  bounds_open (x := v) (rows_bounds ord c (c+1) (ord v C) K) (Nat.le_add_right ..)

/-- Select the q-th cycle. Terminal branches are unreachable at valid indices.
The last two cases either descend through the child or pass it completely.
In particular, passing a sibling stays on v :: vs rather than advancing to vs. -/
def select (q : ℕ) : ℕ → ℕ → List A → CycleForest E → Slice A
  | _, _, [], _ => ⟨0, ∅, ∅, ∅⟩
  | _, _, _ :: _, .nil => ⟨0, ∅, ∅, ∅⟩
  | p, c, v :: vs, .skip F =>
      (select q p c vs F).prepend ⟨v,p,c,c+F.size⟩
  | p, c, v :: vs, .cons C K F =>
      if q = c then
        ⟨c+1+K.size, rows ord p (c+1+K.size) (v :: vs) F, node ord v c C K, ∅⟩
      else if q < c+1+K.size then
        ((select q c (c+1) (ord v C) K).prepend ⟨v,c,c+1,c+1+K.size⟩).adjoin
          (rows ord p (c+1+K.size) (v :: vs) F)
      else
        (select q p (c+1+K.size) (v :: vs) F).adjoin (node ord v c C K)

def treeSlice (x : A) (T : (_ : Finset E) × CycleForest E) (q : ℕ) : Slice A :=
  if q = 0 then ⟨1+T.2.size, ∅, treeRows ord x T, ∅⟩
  else (select ord q 0 1 (ord x T.1) T.2).prepend ⟨x,0,1,1+T.2.size⟩

variable [Fintype A] [Fintype E] {H₀ : WeightedMultigraph A E} {W : Finset A}

theorem select_spec (q p c : ℕ) (l : List A) (F : CycleForest E)
    (hu : Unmasked ord H₀ W l F) (hp : p < c) (hlo : c ≤ q) (hhi : q < c + F.size) :
    (select ord q p c l F).stop ≤ c + F.size ∧
      Correct q (rows ord p c l F) (select ord q p c l F) := by
  induction F generalizing p c l with
  | nil =>
    rw [CycleForest.size] at hhi
    omega
  | skip F ih =>
    cases l with
    | nil => simp [Unmasked] at hu
    | cons v vs =>
      rw [Unmasked] at hu
      rw [CycleForest.size] at hhi
      have h : (select ord q p c vs F).stop ≤ c + F.size ∧
          Correct q (rows ord p c vs F) (select ord q p c vs F) := by
        apply ih <;> assumption
      rw [select, rows, CycleForest.size]
      exact ⟨h.1, h.2.prepend ⟨v,p,c,c+F.size⟩ (hp.trans_le hlo) hlo h.1⟩
  | cons C K F ihK ihF =>
    cases l with
    | nil => simp [Unmasked] at hu
    | cons v vs =>
      rw [Unmasked] at hu
      obtain ⟨_,hK,hF⟩ := hu
      rw [CycleForest.size] at hhi
      have hc := node_bounds ord v c C K
      have hs := rows_bounds ord p (c+1+K.size) (v :: vs) F
      rw [select, rows, CycleForest.size]
      by_cases he : q = c
      · subst q
        rw [if_pos rfl]
        refine ⟨?_, ⟨?_, Finset.union_comm _ _, outside_later hs hp le_rfl,
          inside_of_bounds hc ((Nat.lt_succ_self c).trans_le (Nat.le_add_right (c+1) K.size))⟩⟩
        · change c+1+K.size ≤ c+(K.size+F.size+1)
          omega
        · change c < c+1+K.size
          omega
      · rw [if_neg he]
        by_cases hd : q < c+1+K.size
        · rw [if_pos hd]
          have h : (select ord q c (c+1) (ord v C) K).stop ≤ c+1+K.size ∧
              Correct q (rows ord c (c+1) (ord v C) K) (select ord q c (c+1) (ord v C) K) := by
            apply ihK <;> first | assumption | omega
          have hf := h.2.prepend ⟨v,c,c+1,c+1+K.size⟩ (by change c < q; omega) (by change c+1 ≤ q; omega) h.1
          refine ⟨?_, hf.adjoin (outside_later hs (hp.trans_le hlo) h.1)⟩
          change (select ord q c (c+1) (ord v C) K).stop ≤ c+(K.size+F.size+1)
          omega
        · rw [if_neg hd]
          have h : (select ord q p (c+1+K.size) (v :: vs) F).stop ≤ c+1+K.size+F.size ∧
              Correct q (rows ord p (c+1+K.size) (v :: vs) F)
                (select ord q p (c+1+K.size) (v :: vs) F) := by
            apply ihF <;> first | assumption | omega
          refine ⟨?_, ?_⟩
          · change (select ord q p (c+1+K.size) (v :: vs) F).stop ≤ c+(K.size+F.size+1)
            omega
          · rw [Finset.union_comm]
            exact h.2.adjoin (outside_earlier hc (by omega) (by omega))

/-- No Nodup, chosen orientation, simplicity, or positivity of edge weights is
used here. Membership in Device.candidates supplies the Candidate hypothesis. -/
theorem tree_spec {x : A} {T : (_ : Finset E) × CycleForest E} {k q : ℕ}
    (hc : Candidate ord H₀ W x k T) (hq : q ≤ k) :
    (treeSlice ord x T q).stop ≤ 1 + k ∧
      Correct q (treeRows ord x T) (treeSlice ord x T q) := by
  obtain ⟨_, hu, hk⟩ := hc
  subst k
  rw [treeSlice]
  by_cases e : q = 0
  · subst q
    rw [if_pos rfl]
    refine ⟨le_rfl, ⟨?_, (empty_union _).symm, outside_empty, ?_⟩⟩
    · change 0 < 1 + T.2.size
      omega
    · exact inside_of_bounds (node_bounds ord x 0 T.1 T.2)
        ((Nat.lt_succ_self 0).trans_le (Nat.le_add_right (0+1) T.2.size))
  · rw [if_neg e]
    have h := select_spec ord q 0 1 (ord x T.1) T.2 hu (by omega) (by omega) (by omega)
    exact ⟨h.1, h.2.prepend ⟨x,0,1,1+T.2.size⟩ (by change 0 < q; omega) (by change 1 ≤ q; omega) h.1⟩

noncomputable def mask (X : Finset (Row A)) : ℝ := by
  classical
  exact if Safe X then 1 else 0

lemma Correct.mask_split {P C : Finset (Row A)} (h : Correct q R B) (hi : B.inner = P ∪ C) :
    mask R = mask B.outer * mask (P ∪ C) *
      avoid B.denied (P.image Row.label) * avoid B.denied (C.image Row.label) := by
  have hs := safe_cut h.exterior h.interior
  rw [hi] at hs
  rw [h.parts, hi, mul_assoc _ (avoid B.denied (P.image Row.label)) (avoid B.denied (C.image Row.label)), ← avoid_union, ← Finset.image_union]
  unfold mask avoid
  by_cases hx : Safe B.outer <;> by_cases hpc : Safe (P ∪ C) <;> simp [hs, hx, hpc]

variable [DecidableEq E] (H : WeightedMultigraph A E)

/-- The signed observation of an actual unmasked candidate, without changing
its edge factor, sign convention, or orientation. -/
theorem obs_split {x : A} {T : (_ : Finset E) × CycleForest E} {a : PlaneShape} {q : ℕ}
    {P C : Finset (Row A)} (w : E → ℝ) (hT : T ∈ Device.candidates H ord W x a)
    (hq : q ≤ a.nodes) (hi : (treeSlice ord x T q).inner = P ∪ C) :
    Device.obs H ord w x a.nodes T =
      (-1 : ℝ)^a.nodes * (mask (treeSlice ord x T q).outer * mask (P ∪ C) *
        avoid (treeSlice ord x T q).denied (P.image Row.label) *
        avoid (treeSlice ord x T q).denied (C.image Row.label)) * Device.ratioW H w T := by
  have hc := (Device.mem_candidates H ord).mp hT
  have hs := (tree_spec ord hc.1 hq).2.mask_split hi
  change (-1 : ℝ)^a.nodes * mask (treeRows ord x T) * Device.ratioW H w T = _
  rw [hs]

/-- The graph-to-trace obligations concern only the inner row union and
the extracted forbidden set on positive support, not interval geometry. -/
theorem obs_trace [DecidableEq U] {bs : List (Layer U A)} {u y : U} {z : Trace bs}
    {x : A} {T : (_ : Finset E) × CycleForest E} {a : PlaneShape} {q : ℕ}
    {P C : Finset (Row A)} (w : E → ℝ) (hT : T ∈ Device.candidates H ord W x a)
    (hq : q ≤ a.nodes)
    (h : weight y bs u z ≠ 0 → (treeSlice ord x T q).inner = P ∪ C ∧
      (treeSlice ord x T q).denied = blocked bs u z) :
    (weight y bs u z : ℝ) * Device.obs H ord w x a.nodes T =
      (weight y bs u z : ℝ) * ((-1 : ℝ)^a.nodes *
        (mask (treeSlice ord x T q).outer * mask (P ∪ C) *
          avoid (blocked bs u z) (P.image Row.label) *
          avoid (blocked bs u z) (C.image Row.label)) * Device.ratioW H w T) := by
  by_cases hw : weight y bs u z = 0
  · simp [hw]
  obtain ⟨hi,hb⟩ := h hw
  rw [obs_split ord H w hT hq hi, hb]

end CriticalCounting.Ising.Spine.Window
