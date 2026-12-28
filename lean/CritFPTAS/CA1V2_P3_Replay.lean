import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P2
import CritFPTAS.CA1V2_P3_Initial
import CritFPTAS.CA1V2_P3_Local
import CritFPTAS.CA1V2_P3_Runs
import CritFPTAS.d6phiN_lemmaX

/-!
# CA-1 v2, P3. Gibbs sums of replay histories

CA1V2JA.lean:507–516 and CA1V2JSelected.lean:179. Work with list sums
throughout. At a fixed layer all completed histories have one absorbing
branch. Cancellation of the two interior W7 terms belongs to the whole
layer, with both signs kept at singleton ranges (words.md:72–76).
-/

noncomputable section
namespace CritFPTAS.CA1V2J
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words
variable {d m : ℕ}

namespace P3
open D2 D3

variable (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)
  (w : Word d x.t) (ρ : Fin x.t → Fin m) (u : U3)

/-- The multiset after a common number of rightmost reductions. -/
def layer (n : ℕ) : List (Replay d x.t) :=
  let P := permanents x.P w
  (fun l : List (Replay d x.t) => l.flatMap (reduce L x P))^[n]
    ((original x).map (start L p x P))

theorem layer_succ (n : ℕ) : layer L p x w (n+1) =
    (layer L p x w n).flatMap (reduce L x (permanents x.P w)) :=
  Function.iterate_succ_apply' _ _ _

theorem layer_replay (n : ℕ) {a : Replay d x.t} (ha : a ∈ layer L p x w n) :
    ∃ l, replay Q L.block.g p.R (permanents x.P w) (draw w ρ) a = some l ∧ l.work = a.work := by
  induction n generalizing a with
  | zero =>
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp ha
    exact ⟨D3.initial Q (draw w ρ) (start L p x (permanents x.P w) s),rfl,rfl⟩
  | succ n ih =>
    rw [layer_succ] at ha
    obtain ⟨b,hb,hba⟩ := List.mem_flatMap.mp ha
    obtain ⟨l,hl,hw⟩ := ih hb
    unfold reduce at hba
    split at hba
    · obtain ⟨⟨r,i⟩,hi,rfl⟩ := List.mem_map.mp hba
      refine ⟨l.applyMove r, advance_ok Q r i hl hw (List.mem_zipIdx_iff_getElem?.mp hi), ?_⟩
      unfold Layer.applyMove
      cases r.result <;> rfl
    · rw [List.mem_singleton] at hba
      subst a
      exact ⟨l,hl,hw⟩

/-- Keep the beta and Gibbs summations at the same fixed source. -/
def mass (s : Source d x.t) (l : Layer d) : ℂ :=
  mon (s.degree p.R) u *
    ∑ I ∈ indepSets x.P.G x.P.S, (gibbsW x.P I : ℂ) *
      ((if s.sign then -D3.average x w s l I else D3.average x w s l I : ℝ) : ℂ)

theorem weight_eq_mass {a : Replay d x.t} {l : Layer d}
    (hl : replay Q L.block.g p.R (permanents x.P w) (draw w ρ) a = some l) :
    weight Q L p x w ρ u a = mass p x w u a.src l := by
  simp only [weight,value,hl,mass]

/-- Eliminate the tape lookup without losing duplicate moves. -/
theorem weight_reduce {a : Replay d x.t} {l : Layer d}
    (hl : replay Q L.block.g p.R (permanents x.P w) (draw w ρ) a = some l)
    (hw : l.work = a.work) (hun : unfinishedAny l.work) :
    ((reduce L x (permanents x.P w) a).map (weight Q L p x w ρ u)).sum =
      ((moves L.block.g l.work).map fun b => mass p x w u a.src (l.applyMove b)).sum := by
  rw [hw] at hun ⊢
  rw [reduce, if_pos hun, List.map_map]
  refine congrArg List.sum ?_
  conv_rhs => rw [← List.zipIdx_map_fst (l := moves L.block.g a.work) (i := 0)]
  rw [List.map_map]
  apply List.map_congr_left
  rintro ⟨b,i⟩ hi
  exact weight_eq_mass Q L p x w ρ u
    (advance_ok Q b i hl hw (List.mem_zipIdx_iff_getElem?.mp hi))

/-- The exact change of the grouped sum in a layer. -/
def changeAt (a : Replay d x.t) : ℂ :=
  weight Q L p x w ρ u a -
    ((reduce L x (permanents x.P w) a).map (weight Q L p x w ρ u)).sum

theorem change_finished (a : Replay d x.t) (h : unfinishedAny a.work = false) :
    changeAt Q L p x w ρ u a = 0 := by
  simp [changeAt, reduce, h]

theorem change_live {a : Replay d x.t} {l : Layer d}
    (hl : replay Q L.block.g p.R (permanents x.P w) (draw w ρ) a = some l)
    (hw : l.work = a.work) (hun : unfinishedAny l.work) :
    changeAt Q L p x w ρ u a = mass p x w u a.src l -
      ((moves L.block.g l.work).map fun b => mass p x w u a.src (l.applyMove b)).sum := by
  rw [changeAt,weight_eq_mass Q L p x w ρ u hl,weight_reduce Q L p x w ρ u hl hw hun]

theorem total_change (n : ℕ) :
    (∑ i ∈ range n, ((layer L p x w i).map (changeAt Q L p x w ρ u)).sum) =
      ((layer L p x w 0).map (weight Q L p x w ρ u)).sum -
        ((layer L p x w n).map (weight Q L p x w ρ u)).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, layer_succ, SCGen.sum_map_flatMap]
    unfold changeAt
    simp only [← Fin.sum_univ_fun_getElem, sum_sub_distrib]
    abel

/-- Coverage of all pivots by the g-enlargements of permanent points. -/
def Dense (g t : ℕ) (P : Finset ℕ) : Prop :=
  ∀ i ≤ t, ∃ o ∈ P, i ≤ o + g ∧ o ≤ i + g

theorem dense_short (h : x.t ≤ 2 * L.block.g + 1) :
    Dense L.block.g x.t (permanents x.P w) := by
  obtain ⟨h0,ht⟩ := SCB25.mem_permBare_ends x.P w
  intro i hi
  by_cases he : i ≤ L.block.g
  · exact ⟨0,h0,by omega,by omega⟩
  · exact ⟨x.t,ht,by omega,by omega⟩

theorem dense_finished (hd : Dense L.block.g x.t (permanents x.P w))
    {s : Source d x.t} (hs : s ∈ original x) :
    unfinishedAny (start L p x (permanents x.P w) s).work = false := by
  let P := insert 0 (insert x.t (permanents x.P w))
  let U := D2.support p.R s ∪ P
  have hu : ∀ i ∈ U, i ≤ x.t := by
    intro i hi
    rcases mem_union.mp hi with hi | hi
    · exact support_bound hs i hi
    rcases mem_insert.mp hi with h | hi
    · omega
    rcases mem_insert.mp hi with h | hi
    · omega
    exact perm_bound x w i hi
  apply List.any_eq_false.mpr
  intro a ha
  change a ∈ (spans L.block.g x.t U).map (item p.R s P) at ha
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
  have he := mem_spans.mp hz
  obtain ⟨o,ho,h₁,h₂⟩ := hd z.2 he.le
  have hp : o ∈ P := mem_insert_of_mem (mem_insert_of_mem ho)
  have hn : ¬ Disjoint P (Icc z.1 z.2) := fun h =>
    disjoint_left.mp h hp (he.gap hu (mem_union_right _ hp) ⟨he.ord.trans h₁,h₂⟩)
  rw [item,if_neg hn]
  exact Bool.false_ne_true

theorem dense_layer (hd : Dense L.block.g x.t (permanents x.P w)) (n : ℕ) :
    layer L p x w n = (original x).map (start L p x (permanents x.P w)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [layer_succ,ih]
    generalize he : original x = l
    have hs : ∀ s ∈ l, s ∈ original x := by rw [he]; exact fun _ h => h
    clear he
    induction l with
    | nil => rfl
    | cons s l ih =>
      rw [List.map_cons,List.flatMap_cons,ih (fun i hi => hs i (List.mem_cons_of_mem _ hi))]
      rw [reduce, dense_finished L p x w hd (hs s List.mem_cons_self)]
      rfl

end P3

open P3
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)

/-- Exact criterion for the grouped field, retaining one sum over all histories per layer. -/
theorem grouped_iff (ho : OK (plan hd Q ε h).K ε p x) (w : Word d x.t) (hw : x.P.live w)
    (ρ : Fin x.t → Fin m) (u : U3) :
    let L := plan hd Q ε h
    evalC3 (u 0) (u 1) (u 2) (Cpoly x.P Q p.R x.t w ρ) =
      ((finals L p x (permanents x.P w)).map (weight Q L p x w ρ u)).sum ↔
    (∑ i ∈ range (rounds L p x (permanents x.P w)),
      ((layer L p x w i).map (changeAt Q L p x w ρ u)).sum) = 0 := by
  dsimp only
  rw [total_change, sub_eq_zero, grouped_start hd Q ε h p x ho w hw ρ u]
  rfl

/-- Grouped at every covered path, including all horizons up to 2g+1. -/
theorem grouped_dense (ho : OK (plan hd Q ε h).K ε p x) (w : Word d x.t) (hw : x.P.live w)
    (hp : Dense (plan hd Q ε h).block.g x.t (permanents x.P w))
    (ρ : Fin x.t → Fin m) (u : U3) :
    evalC3 (u 0) (u 1) (u 2) (Cpoly x.P Q p.R x.t w ρ) =
      ((finals (plan hd Q ε h) p x (permanents x.P w)).map
        (weight Q (plan hd Q ε h) p x w ρ u)).sum := by
  rw [grouped_start hd Q ε h p x ho w hw ρ u]
  exact congrArg (fun l => (l.map (weight Q (plan hd Q ε h) p x w ρ u)).sum)
    (dense_layer _ p x w hp (rounds (plan hd Q ε h) p x (permanents x.P w))).symm


namespace P3

open D3 SC.Phi.N.lemmaB_inj_aux

/-! ## W7. The orbit parameter and its two omissions

The loss on a single replay is the sum of the missing interior terms,
and can be nonzero. Work with a list of translates including all copies.
Only the exterior test times the scalar and the pivot offset matter to
the summation, so we may push forward to these smaller data.
-/

theorem orbit_bounds (b : Move d) {g : ℕ} (hg : 1 ≤ g) (hse : b.word.s ≤ b.word.e)
    (hl : g ≤ b.gapL) (hr : g ≤ b.gapR) :
    (b.orbit g).1 ≤ b.word.s ∧ b.word.s ≤ (b.orbit g).2 ∧
    (b.gapL = g ↔ b.word.s = (b.orbit g).1) ∧
    (b.gapR = g ↔ b.word.s = (b.orbit g).2) := by
  simp only [Move.gapL,Move.gapR,gapB,Item.lo,Item.hi,Move.orbit,SC.Phi.Rec.span] at *
  omega

theorem width_shift (δ : ℕ) (v : WWord d) : width (shW δ v) = width v := by
  cases hs : v.st <;> simp [width,shW,shSt,shR,hs,SC.Phi.Rec.span] <;> omega

theorem pins_shift (δ : ℕ) (v : WWord d) : pins (shW δ v) = pins v := by
  unfold pins
  rw [width_shift]
  cases hs : v.st <;> simp [shW,shSt,shS,hs,shR,Nat.add_sub_add_right]

theorem pivot_shift (δ : ℕ) (v : WWord d) : pivot (shW δ v) = pivot v + δ := by
  cases hs : v.st <;> simp [pivot,shW,shSt,shS,hs,shR]

/-- Translating a table in formal coordinates preserves the pinned scalar. -/
theorem mean_shift (δ : ℕ) (v : WWord d) (f h : Table d)
    (he : ∀ I, h (formal d (v.s+δ) (width v) I) = f (formal d v.s (width v) I)) :
    D3.mean (shW δ v) h = D3.mean v f := by
  let mu (n : ℕ) (S : Finset Site) (a : Finset Site → ℝ) :=
    (∑ I : Cat.CatΩ d n S, Cat.catWt d n S I * a I.val) / ∑ I, Cat.catWt d n S I
  change mu (width (shW δ v)) (pins (shW δ v)) (fun I =>
    h (formal d (v.s+δ) (width (shW δ v)) I)) =
    mu (width v) (pins v) (fun I => f (formal d v.s (width v) I))
  rw [width_shift,pins_shift,funext he]

/-- An orbit stores the absolute interval of old starts. The function at an
index is the exterior-weighted forward spin at that start and fixed offset. -/
structure Orbit where
  lo : ℕ
  hi : ℕ
  test : ℕ → ℂ

def Orbit.delta (o : Orbit) (i : ℕ) :=
  (if i = o.hi then 0 else o.test i) - (if i = o.lo then 0 else o.test (i-1))

def Orbit.entries (o : Orbit) : List (Orbit × ℕ) :=
  (List.range (o.hi + 1 - o.lo)).map fun j => (o,o.lo+j)

def interior (r : Orbit × ℕ) := r.1.delta r.2

theorem Orbit.telescope (o : Orbit) : (o.entries.map interior).sum = 0 := by
  have partial_sum (k : ℕ) (hk : o.lo + k ≤ o.hi) :
      ((List.range (k+1)).map fun i => o.delta (o.lo+i)).sum =
        if o.lo+k = o.hi then 0 else o.test (o.lo+k) := by
    induction k with
    | zero => simp [Orbit.delta]
    | succ k ih =>
      rw [List.range_succ,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton,
        ih (by omega),if_neg (by omega)]
      unfold Orbit.delta
      rw [if_neg (show o.lo+(k+1) ≠ o.lo by omega),
        show o.lo+(k+1)-1 = o.lo+k by omega]
      abel
  by_cases h : o.lo ≤ o.hi
  · rw [Orbit.entries,List.map_map,show o.hi+1-o.lo = (o.hi-o.lo)+1 by omega]
    simpa [Function.comp_def,interior,Nat.add_sub_of_le h] using
      partial_sum (o.hi-o.lo) (by omega)
  · simp [Orbit.entries,show o.hi+1-o.lo = 0 by omega]

theorem telescope_layer (r : List (Orbit × ℕ)) (H : List Orbit)
    (h : r.Perm (H.flatMap Orbit.entries)) : (r.map interior).sum = 0 := by
  rw [(h.map interior).sum_eq,SCGen.sum_map_flatMap]
  simp [Orbit.telescope, List.map_const']


variable (L : Plan d) (w : Word d x.t) (ρ : Fin x.t → Fin m) (u : U3)

/-- Gibbs mass of a table with a fixed source, retaining the common side permutations. -/
def tableMass (s : Source d x.t) (f : Table d) : ℂ :=
  mon (s.degree p.R) u *
    ∑ I ∈ indepSets x.P.G x.P.S, (gibbsW x.P I : ℂ) *
      let val := (∑ β : Beta d x.t, f (physical x w s β I)) / (Fintype.card (Beta d x.t) : ℝ)
      ((if s.sign then -val else val : ℝ) : ℂ)

theorem mass_table (s : Source d x.t) (l : Layer d) :
    mass p x w u s l = tableMass p x w u s l.eval := rfl

theorem table_sub (s : Source d x.t) (f g : Table d) :
    tableMass p x w u s (fun σ => f σ - g σ) =
      tableMass p x w u s f - tableMass p x w u s g := by
  unfold tableMass
  rw [← mul_sub,← sum_sub_distrib]
  refine congrArg _ (sum_congr rfl fun I _ => ?_)
  cases hs : s.sign <;> simp [sum_sub_distrib,sub_div,mul_sub,neg_sub]; abel

theorem table_sum {α : Type} (s : Source d x.t) (l : List α) (f : α → Table d) :
    tableMass p x w u s (fun σ => (l.map fun a => f a σ).sum) =
      (l.map fun a => tableMass p x w u s (f a)).sum := by
  have plus (g h : Table d) : tableMass p x w u s (fun σ => g σ + h σ) =
      tableMass p x w u s g + tableMass p x w u s h := by
    unfold tableMass
    rw [← mul_add,← sum_add_distrib]
    refine congrArg _ (sum_congr rfl fun I _ => ?_)
    cases hs : s.sign <;> simp [sum_add_distrib,add_div,mul_add]; abel
  induction l with
  | nil => simp [tableMass]
  | cons a l ih => simp only [List.map_cons,List.sum_cons,plus,ih]

/-- The exterior of the active word in an actual replay. -/
def outside (l : Layer d) (pre post : List (Item d)) : Table d := fun σ =>
  ((words (pre ++ post)).map fun v => (expose v.st (l.free v)).eval σ).prod *
    (l.frozen.map fun z => z.2 σ).prod

theorem layer_at (l : Layer d) {pre post : List (Item d)} {v : WWord d}
    (he : l.work = pre ++ .wd v :: post) : l.eval =
      fun σ => outside l pre post σ * (expose v.st (l.free v)).eval σ := by
  funext σ
  simp [Layer.eval,he,words,outside]
  ring

/-- Half of the coefficient of F in the W6 chain. -/
def half (v : WWord d) (f : Table d) : ℝ :=
  match v.st with
  | .U1 _ => ((d:ℝ) - 1) * (D3.mean v f / ((d:ℝ) - 1)) / 2
  | .U2 _ .F => D3.mean v f / 2
  | _ => 0

theorem half_shift (δ : ℕ) (v : WWord d) (f h : Table d)
    (he : ∀ I, h (formal d (v.s+δ) (width v) I) = f (formal d v.s (width v) I)) :
    half (shW δ v) h = half v f := by
  unfold half
  rw [mean_shift δ v f h he]
  cases hv : v.st <;> simp [shW,shSt,hv]
  rename_i i m
  cases m <;> rfl

def scalarRow : WSt d → Bool
  | .U1 _ | .U2 _ .F => true
  | _ => false

def contribution (v : WWord d) (f A : Table d) (i : ℕ) : Table d := fun σ =>
  A σ * (half v f * σ.forward (i + (pivot v - v.s),.F))

theorem contribution_shift (δ : ℕ) (v : WWord d) (f h A : Table d)
    (he : ∀ I, h (formal d (v.s+δ) (width v) I) = f (formal d v.s (width v) I)) :
    contribution (shW δ v) h A = contribution v f A := by
  unfold contribution
  rw [half_shift δ v f h he,pivot_shift]
  simp [shW,shR,Nat.add_sub_add_right]

/-- The B0 and C0 terms of the increment are both indexed by the old start. -/
def record (g : ℕ) (s : Source d x.t) (l : Layer d) : Option (Orbit × ℕ) :=
  match focus l.work with
  | none => none
  | some (pre,b,v,c,post) =>
    if !v.mrk && scalarRow v.st then
      let A := outside l (pre ++ [b]) (c :: post)
      some (⟨b.hi+1+g,c.lo-(g+v.span),
        fun i => tableMass p x w u s (contribution v (l.free v) A i)⟩,v.s)
    else none

def entry (a : Replay d x.t) : Option (Orbit × ℕ) :=
  (replay Q L.block.g p.R (permanents x.P w) (draw w ρ) a).bind
    (record p x w u L.block.g a.src)

theorem entry_eq {l : Layer d} {a : Replay d x.t}
    (hl : replay Q L.block.g p.R (permanents x.P w) (draw w ρ) a = some l) :
    entry Q p x L w ρ u a = record p x w u L.block.g a.src l := by
  simp [entry,hl]

def loss (r : Option (Orbit × ℕ)) : ℂ := (r.map interior).getD 0

theorem layer_balance (i : ℕ)
    (hr : ∀ a ∈ layer L p x w i, changeAt Q L p x w ρ u a = loss (entry Q p x L w ρ u a))
    (hc : ∃ H : List Orbit, ((layer L p x w i).filterMap (entry Q p x L w ρ u)).Perm
      (H.flatMap Orbit.entries)) :
    ((layer L p x w i).map (changeAt Q L p x w ρ u)).sum = 0 := by
  obtain ⟨H,hH⟩ := hc
  refine Eq.trans ?_ (telescope_layer _ H hH)
  rw [List.map_congr_left hr]
  generalize layer L p x w i = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,ih]
    cases h : entry Q p x L w ρ u a <;>
      simp only [List.map_cons,List.sum_cons,List.filterMap_cons,h,loss,Option.map,
        Option.getD,zero_add]

end P3

namespace P3
open D3 SC.Phi.N SC.Phi.N.lemmaB_inj_aux

section Reachable

variable (L : Plan d) (w : Word d x.t) {n : ℕ} {a : Replay d x.t}

theorem layer_reach (ha : a ∈ layer L p x w n) :
    a.src ∈ original x ∧
    Reach L.block.g (start L p x (permanents x.P w) a.src).work a.work := by
  induction n generalizing a with
  | zero =>
    obtain ⟨s,h,rfl⟩ := List.mem_map.mp ha
    exact ⟨h, Reach.refl⟩
  | succ n ih =>
    rw [layer_succ] at ha
    obtain ⟨b,hb,hba⟩ := List.mem_flatMap.mp ha
    unfold reduce at hba
    split at hba
    · rename_i hun
      obtain ⟨⟨r,i⟩,hi,rfl⟩ := List.mem_map.mp hba
      have hm : r.work ∈ (moves L.block.g b.work).map Move.work :=
        List.mem_map.mpr ⟨r,List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hi),rfl⟩
      rw [exact_stages _ hun] at hm
      obtain ⟨v,hv,he⟩ := List.mem_filterMap.mp hm
      change v = some r.work at he
      subst v
      exact ⟨(ih hb).1,Reach.tail (ih hb).2 hv⟩
    · rw [List.mem_singleton] at hba
      subst a
      exact ih hb

theorem layer_valid (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (ha : a ∈ layer L p x w n) :
    Inv L.block.g a.work ∧ none ∉ SC.Phi.step L.block.g a.work := by
  obtain ⟨hs,he⟩ := layer_reach p x L w ha
  have hP : ∀ i ∈ insert 0 (insert x.t (permanents x.P w)), i ≤ x.t := by
    simp only [mem_insert]
    rintro i (rfl|rfl|hi)
    · exact Nat.zero_le _
    · exact le_rfl
    · exact perm_bound x w i hi
  have hc := initial_ok hs hr (le_trans (by decide : 1 ≤ 2) hg) hP
    (mem_insert_self ..) (mem_insert_of_mem (mem_insert_self ..))
  exact ⟨SC.Phi.N.lemmaI hc hg he, SC.Phi.N.lemmaX SC.Phi.N.lemmaI hc hg he⟩

theorem layer_focus (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (ha : a ∈ layer L p x w n)
    (hu : unfinishedAny a.work = true) :
    ∃ pre b v c post, focus a.work = some (pre,b,v,c,post) ∧
      v.st.unfinished = true ∧
      b.hi + L.block.g < v.s ∧ v.s ≤ v.e ∧ v.e + L.block.g < c.lo ∧
      ∀ es ∈ coreEvs L.block.g b v c, ∃ y, nw L.block.g b v c es = some y := by
  obtain ⟨hi,hx⟩ := layer_valid p x L w hr hg ha
  rw [SC.Phi.step,if_pos hu] at hx
  cases hf : focus a.work with
  | none => simp [hf] at hx
  | some win =>
    obtain ⟨pre,b,v,c,post⟩ := win
    obtain ⟨he,hv,_⟩ := focus_spec hf
    have hgap := hi.gap
    rw [he,lemmaI_gap_append] at hgap
    have hv' := hi.lohi (.wd v) (by rw [he]; simp)
    refine ⟨pre,b,v,c,post,rfl,hv,hgap.2.1.1,hv',hgap.2.1.2.1,?_⟩
    intro es hes
    rw [hf] at hx
    simp only [fus_stage] at hx
    cases hy : nw L.block.g b v c es with
    | some y => exact ⟨y,rfl⟩
    | none =>
      exfalso
      apply hx
      refine List.mem_map.mpr ⟨out L.block.g b v c es,List.mem_map_of_mem hes,?_⟩
      rw [out_eq_nw,hy]
      rfl

theorem change_done (ρ : Fin x.t → Fin m) (u : U3)
    (ha : a ∈ layer L p x w n) (hu : unfinishedAny a.work = false) :
    changeAt Q L p x w ρ u a = loss (entry Q p x L w ρ u a) := by
  obtain ⟨l,hl,hw⟩ := layer_replay Q L p x w ρ n ha
  rw [change_finished Q L p x w ρ u a hu,entry_eq Q p x L w ρ u hl,record,hw]
  cases hf : focus a.work with
  | none => rfl
  | some win =>
    obtain ⟨pre,b,v,c,post⟩ := win
    have h := unf_of_focus hf
    simp [hu] at h

end Reachable
end P3


namespace P3
open D3 SC.Phi.N.lemmaB_inj_aux

section Entries

variable {g : ℕ} {l : Layer d}

theorem separated : ∀ {c : List (Item d)}, GapRule g c → (∀ a ∈ c, a.lo ≤ a.hi) →
    c.Pairwise (fun a b => a.hi + g < b.lo)
  | [], _, _ => List.Pairwise.nil
  | [_], _, _ => by simp
  | a :: b :: c, hg, h => by
    have hp := separated (c := b :: c) hg.2 (fun y hy => h y (List.mem_cons_of_mem _ hy))
    refine List.pairwise_cons.mpr ⟨?_,hp⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hg.1
    have := h b (by simp)
    have := (List.pairwise_cons.mp hp).1 y hy
    have := hg.1
    omega

theorem words_nd {c : List (Item d)} (hi : Inv g c) : (words c).Nodup := by
  have hp := separated hi.gap hi.lohi
  have hn : c.Nodup := by
    refine List.Pairwise.imp_of_mem ?_ hp
    rintro a b ha hb hab rfl
    have := hi.lohi a ha
    omega
  clear hi hp
  induction c with
  | nil => exact List.nodup_nil
  | cons a c ih =>
    rw [List.nodup_cons] at hn
    cases a with
    | ob => exact ih hn.2
    | wd v =>
      refine List.nodup_cons.mpr ⟨?_,ih hn.2⟩
      intro hv
      obtain ⟨it,hit,he⟩ := List.mem_filterMap.mp hv
      cases it with
      | ob => contradiction
      | wd v' =>
        change some v' = some v at he
        exact hn.1 ((Option.some.inj he) ▸ hit)

private theorem peel {α : Type} [BEq α] [LawfulBEq α] (f : α → ℝ) {xs ys : List α}
    (h : xs.Subperm ys) :
    ((xs.foldl List.erase ys).map f).prod * (xs.map f).prod = (ys.map f).prod := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have hp := List.perm_cons_erase (h.subset List.mem_cons_self)
    have h' : xs.Subperm (ys.erase a) :=
      (List.subperm_cons a).mp (h.trans hp.subperm)
    rw [(hp.map f).prod_eq,List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,
      List.foldl_cons,← ih h']
    ring

def Keeps (f : D3.Factor d) : Item d → Prop
  | .ob .. => True
  | .wd v => (keptSides v.st).Subperm f.sides ∧ (keptForward v.st).Subperm f.forward

theorem reattach {f : D3.Factor d} {v : WWord d} (h : Keeps f (.wd v)) (σ : Spins d) :
    (expose v.st (f.multiplier v.st)).eval σ = f.eval σ := by
  simp only [expose, D3.Factor.multiplier,D3.Factor.eval]
  conv_rhs => rw [← peel σ.side h.1,← peel σ.forward h.2]
  ring!


theorem move_insert (b : Move d) (hn : (words b.work).Nodup)
    (hk : Keeps (l.product b) b.result) :
    (l.applyMove b).eval =
      fun σ => outside l (b.pre ++ if jLE b.events then [] else [b.left])
        ((if jRE b.events then [] else [b.right]) ++ b.post) σ * (l.product b).eval σ := by
  let pre := b.pre ++ if jLE b.events then [] else [b.left]
  let post := (if jRE b.events then [] else [b.right]) ++ b.post
  have hw : b.work = pre ++ b.result :: post := by
    simp only [pre,post,Move.work,wrap,List.append_assoc,List.nil_append,List.cons_append]
  funext σ
  cases hr : b.result with
  | ob a e att =>
    simp [Layer.applyMove,hr,Layer.eval,hw,words,outside,pre,post]
    ring
  | wd v =>
    rw [hw,hr] at hn
    rw [hr] at hk
    let f := Function.update l.free v ((l.product b).multiplier v.st)
    have h₁ : v ∉ words pre ∧ v ∉ words post := by
      rw [words,List.filterMap_append,List.filterMap_cons] at hn
      change (words pre ++ v :: words post).Nodup at hn
      obtain ⟨_,hv,hdis⟩ := List.nodup_append.mp hn
      exact ⟨fun h => hdis v h v List.mem_cons_self rfl,(List.nodup_cons.mp hv).1⟩
    have h₂ : outside ⟨b.work,f,l.frozen⟩ pre post σ = outside l pre post σ := by
      unfold outside
      have h₃ : v ∉ words (pre ++ post) := by
        simpa [words] using h₁
      congr 2
      apply List.map_congr_left
      intro y hy
      have hyv : y ≠ v := by rintro rfl; contradiction
      simp [f,hyv]
    change (l.applyMove b).eval σ = outside l pre post σ * _
    rw [Layer.applyMove,hr]
    change (Layer.eval ⟨b.work,f,l.frozen⟩ σ) = _
    rw [layer_at _ (show (Layer.mk b.work f l.frozen).work = pre ++ .wd v :: post
      by rw [← hr]; exact hw)]
    dsimp only
    rw [h₂]
    simp only [f, Function.update_self,reattach hk]

set_option maxHeartbeats 800000 in
theorem move_eval (b : Move d) (hn : (words b.work).Nodup)
    (hk : Keeps (l.product b) b.result) :
    (l.applyMove b).eval =
      fun σ => outside l (b.pre ++ [b.left]) (b.right :: b.post) σ *
        ((primary b.word (l.free b.word) b.events).eval σ * (runProduct b.runs).eval σ) := by
  rw [move_insert b hn hk]
  have ht (f h : D3.Factor d) (σ : Spins d) :
      (f.times h).eval σ = f.eval σ * h.eval σ := by
    simp [D3.Factor.times,D3.Factor.eval]
    ring
  funext σ
  rw [Layer.product,ht,ht,ht]
  cases hL : jLE b.events <;> cases hR : jRE b.events <;>
    cases hl : b.left <;> cases hr : b.right <;>
    simp [outside,words,Layer.neighbor,D3.Factor.eval] <;> ring

end Entries
end P3


namespace P3
open D3 SC.Phi.N.lemmaB_inj_aux

section RowA

variable {L : Plan d} {w : Word d x.t} {n : ℕ} {a : Replay d x.t} {l : Layer d}

theorem move_nd (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (ha : a ∈ layer L p x w n) (hu : unfinishedAny a.work = true)
    {r : Move d} (hr' : r ∈ moves L.block.g a.work) : (words r.work).Nodup := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hr'
  have hm : advance L.block.g (permanents x.P w) a r i ∈ layer L p x w (n+1) := by
    rw [layer_succ]
    refine List.mem_flatMap.mpr ⟨a,ha,?_⟩
    rw [reduce,if_pos hu]
    exact List.mem_map.mpr ⟨(r,i),List.mem_zipIdx_iff_getElem?.mpr hi,rfl⟩
  exact words_nd (layer_valid p x L w hr hg hm).1

theorem rowA (ρ : Fin x.t → Fin m) (u : U3)
    (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (ha : a ∈ layer L p x w n)
    (hl : replay Q L.block.g p.R (permanents x.P w) (draw w ρ) a = some l)
    (hw : l.work = a.work) {pre post : List (Item d)} {b c : Item d} {v : WWord d}
    (hf : focus l.work = some (pre,b,v,c,post)) (hm : v.mrk = true)
    (s : Side d) (hv : v.st = .U1 s ∨ ∃ p, v.st = .U3 s p) :
    changeAt Q L p x w ρ u a = loss (entry Q p x L w ρ u a) := by
  let y : WWord d := ⟨evR v [.rowA] [],.CP s,true⟩
  let r : Move d := ⟨pre,b,v,c,post,[.rowA],.wd y⟩
  have hb : brOf v [.rowA] = some (.fin [.rowA] [] (.CP s) true) := by
    unfold brOf
    rcases hv with h | ⟨i,h⟩ <;> rw [hm,h]
  have he : coreEvs L.block.g b v c = [[.rowA]] := by
    unfold coreEvs
    rcases hv with h | ⟨i,h⟩ <;> rw [hm,h]
  have hmv : moves L.block.g l.work = [r] := by
    simp only [moves,hf,he,List.filterMap_cons,nw,hb]
    rfl
  have hnd : (words r.work).Nodup := by
    rw [hw] at hmv
    exact move_nd p x hr hg ha (hw ▸ unf_of_focus hf) (by rw [hmv]; simp)
  have hruns : r.runs = [] := by simp [r,Move.runs,hb]
  have hpri : primary v (l.free v) [.rowA] = expose v.st (l.free v) := by
    unfold primary
    rcases hv with h | ⟨i,h⟩ <;> rw [h]
  have hk : Keeps (l.product r) r.result := by
    rw [Layer.product,hruns]
    change Keeps ((((primary v (l.free v) [.rowA]).times (runProduct [])).times
      (l.neighbor false c)).times (l.neighbor false b)) (.wd y)
    rw [hpri]
    rcases hv with h | ⟨i,h⟩ <;> rw [h] <;>
      exact ⟨List.Subperm.refl _,List.nil_subperm⟩
  have hv' : l.work = (pre ++ [b]) ++ .wd v :: c :: post := by
    simpa using (focus_spec hf).1
  have heq : (l.applyMove r).eval = l.eval := by
    rw [move_eval r hnd hk,hruns,layer_at l hv']
    simp [r,hpri,runProduct,D3.Factor.eval]
  rw [change_live Q L p x w ρ u hl hw (unf_of_focus hf),hmv,List.map_singleton,
    List.sum_singleton,mass_table,mass_table,heq,sub_self,entry_eq Q p x L w ρ u hl]
  simp [record,hf,hm,loss]

end RowA
end P3


namespace P3
open D3 AH.N.RD8S

section Laws

variable (w : Word d x.t) (u : U3) (s : Source d x.t)

/-- The signed average and the Gibbs sum can be interchanged even with
repeated words and repeated sources. -/
theorem table_gibbs (f : Table d) :
    tableMass p x w u s f =
      mon (s.degree p.R) u *
        (((if s.sign then (-1:ℝ) else 1) *
          (∑ β : Beta d x.t, expect x.P (fun I => f (physical x w s β I))) /
          (Fintype.card (Beta d x.t) : ℝ) : ℝ) : ℂ) := by
  unfold tableMass expect
  rw [sum_comm]
  conv_rhs => enter [2]; rw [mul_sum,sum_div,Complex.ofReal_sum]
  refine congrArg _ (sum_congr rfl fun I _ => ?_)
  rw [← mul_sum]
  cases hs : s.sign <;> simp <;> ring

theorem table_expect {f h : Table d}
    (he : ∀ β : Beta d x.t,
      expect x.P (fun I => f (physical x w s β I)) =
      expect x.P (fun I => h (physical x w s β I))) :
    tableMass p x w u s f = tableMass p x w u s h := by
  rw [table_gibbs,table_gibbs]
  simp_rw [he]

theorem table_project (v : WWord d) (f A : Table d)
    (hc : ∀ β : Beta d x.t, ∃ z, Embeds x.P v f (fun I => A (physical x w s β I))
      (physical x w s β) z) (hd : 2 ≤ d) :
    tableMass p x w u s (fun σ => A σ * f σ) =
      tableMass p x w u s (fun σ => A σ * (D3.mean v f + ∑ y ∈ leaves v, leafValue v f σ y)) := by
  apply table_expect
  intro β
  obtain ⟨z,hz⟩ := hc β
  exact project_gibbs hd hz

theorem table_run {g i b n : ℕ} {dir : Dir} (A : Table d) (hd : 2 ≤ d) (hn : g ≤ b+n)
    (he : ∀ β : Beta d x.t, ∃ z,
      Path.Clean x.P (physical x w s β) (along dir i) z
        (fun I => A (physical x w s β I)) (b+n-g) ∧
      ∀ k < b+n-g, Path.Segment x.P (physical x w s β) (along dir i) z
        (fun I => A (physical x w s β I)) k) :
    tableMass p x w u s (fun σ => A σ * σ.path i dir) =
      ((runOut g i b n dir).map fun o =>
        tableMass p x w u s (fun σ => A σ * outcome dir i b σ o)).sum := by
  rw [← table_sum]
  apply table_expect
  intro β
  obtain ⟨z,hc,hs⟩ := he β
  rw [run_sum hd hn hc hs]
  simp only [expect,← Fin.sum_univ_fun_getElem]
  rw [sum_comm]
  simp [mul_sum]


/-- A test which is independent of the formal names of the sides at i. -/
def Blind (A : Table d) (i : ℕ) : Prop :=
  ∀ σ τ : Spins d, σ.a = τ.a → (∀ k, k ≠ i → σ.z k = τ.z k) → A σ = A τ

theorem side_swap (A : Table d) (i : Fin x.t) (hi : i ∉ s.centered)
    (hb : Blind A i.val) (j k : Fin (d-1)) (I : Finset x.V) :
    (∑ β : Beta d x.t, A (physical x w s β I) * (physical x w s β I).side ⟨i.val,j⟩) =
     ∑ β : Beta d x.t, A (physical x w s β I) * (physical x w s β I).side ⟨i.val,k⟩ := by
  let τ : Beta d x.t := Function.update 1 i (Equiv.swap j k)
  rw [← Equiv.sum_comp (Equiv.mulRight τ)]
  refine sum_congr rfl fun β _ => ?_
  change A (physical x w s (β * τ) I) * (physical x w s (β * τ) I).side ⟨i.val,j⟩ = _
  have he : A (physical x w s (β * τ) I) = A (physical x w s β I) := by
    refine hb _ _ ?_ ?_
    · rfl
    intro k hk
    funext a
    by_cases h : k < x.t
    · have hn : (⟨k,h⟩ : Fin x.t) ≠ i := fun e => hk (congrArg Fin.val e)
      simp [physical,h,τ,hn]
    · simp [physical,h]
  rw [he]
  simp [Spins.side,physical,hi,τ]

theorem side_average (hd : 2 ≤ d) (A : Table d) (i : Fin x.t) (hi : i ∉ s.centered)
    (hb : Blind A i.val) (j : Fin (d-1)) (c : ℝ) :
    tableMass p x w u s (fun σ => A σ * (c * σ.side ⟨i.val,j⟩)) =
      tableMass p x w u s (fun σ => A σ * (c / ((d:ℝ)-1) * sideSum σ i.val)) := by
  unfold tableMass
  refine congrArg _ (sum_congr rfl fun I _ => ?_)
  have hsum : (∑ β : Beta d x.t, A (physical x w s β I) * sideSum (physical x w s β I) i.val) =
      ((d:ℝ)-1) * ∑ β : Beta d x.t, A (physical x w s β I) *
        (physical x w s β I).side ⟨i.val,j⟩ := by
    simp only [sideSum,mul_sum]
    rw [sum_comm]
    simp_rw [fun k => side_swap x w s A i hi hb k j I]
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_sub (by omega),Nat.cast_one,
      mul_sum]
  have hex (a : ℝ) (f : Spins d → ℝ) :
      (∑ β : Beta d x.t, A (physical x w s β I) * (a * f (physical x w s β I))) =
        a * ∑ β : Beta d x.t, A (physical x w s β I) * f (physical x w s β I) := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm ..
  have hn : (d:ℝ) - 1 ≠ 0 := by
    have : (2:ℝ) ≤ d := by exact_mod_cast hd
    linarith
  dsimp only
  rw [hex c (fun σ => σ.side ⟨i.val,j⟩),hex _ (fun σ => sideSum σ i.val),hsum,
    ← mul_assoc,div_mul_cancel₀ _ hn]


/-- The completely expanded scalar block before the two endpoint tests. -/
theorem table_chain (hd : 2 ≤ d) (hw : x.P.live w) (A : Table d)
    (k : Fin x.t) (hp : 0 < k.val) (ht : k.val + 1 < x.t)
    (ha : ∀ β : Beta d x.t, ∀ I,
      A (physical x w s β (insert (pivAt x.P w k) I)) =
      A (physical x w s β (I.erase (pivAt x.P w k)))) (e f : ℝ) :
    tableMass p x w u s (fun σ => A σ * (e * sideSum σ k.val + f * σ.forward (k.val,.F))) =
      tableMass p x w u s (fun σ => A σ * (chain k.val e f [.sM]).eval σ) +
      ((sdProducts d).map fun c => tableMass p x w u s (fun σ => A σ *
        ((chain k.val e f [.sD c.1 c.2.1 c.2.2]).eval σ * outward σ k.val c))).sum +
      tableMass p x w u s (fun σ => A σ * ((f + ((d:ℝ)-1)*e) / 2 * σ.forward (k.val,.F))) -
      tableMass p x w u s (fun σ => A σ * ((f + ((d:ℝ)-1)*e) / 2 * σ.forward (k.val-1,.F))) := by
  have add (B C : Table d) :
      tableMass p x w u s (fun σ => B σ + C σ) =
        tableMass p x w u s B + tableMass p x w u s C := by
    simpa using table_sum p x w u s [B,C] id
  have h₁ : tableMass p x w u s (fun σ => A σ *
      (e * sideSum σ k.val + f * σ.forward (k.val,.F))) =
      tableMass p x w u s (fun σ => A σ * chainValue σ k.val e f) := by
    apply table_expect
    intro β
    let b : Fin x.t := ⟨k.val-1,by omega⟩
    let y : Fin x.t := ⟨k.val+1,ht⟩
    have hs := physical_star hw s β k b y (Nat.sub_add_cancel hp) rfl
    exact scalar_chain hd hp hs (ha β) e f
  rw [h₁,← table_sum,← add,← add,← table_sub]
  refine congrArg _ (funext fun σ => ?_)
  simp only [chainValue,List.sum_map_mul_left,chain_products]
  simp [chain,D3.Factor.eval]
  ring

open SC.Phi.N.lemmaB_inj_aux

set_option maxHeartbeats 600000 in

/-- Selecting only the extreme T moves leaves the discrete derivative of the
absolute-start contribution. The sD hypotheses refer to entire run lists. -/
theorem chain_balance {g : ℕ} (b c : Item d) (v : WWord d)
    (F A : Table d) (e f : ℝ) (B : List (Ev d) → ℂ)
    (hl : b.hi + g < v.s) (hr : v.e + g < c.lo)
    (h₁ : v.s ≤ pivot v) (h₂ : pivot v ≤ v.e)
    (hc : half v F = (f + ((d:ℝ)-1)*e) / 2)
    (hm : B [.sM] = tableMass p x w u s (fun σ => A σ * (chain (pivot v) e f [.sM]).eval σ))
    (hd : ∀ a ∈ sdProducts d, ((sdEvs g b v c (pivot v) a).map fun es =>
      B (.sD a.1 a.2.1 a.2.2 :: es)).sum = tableMass p x w u s (fun σ => A σ *
        ((chain (pivot v) e f [.sD a.1 a.2.1 a.2.2]).eval σ * outward σ (pivot v) a)))
    (hp : gapB (.wd v) c = g → B [.sTp] = tableMass p x w u s
      (fun σ => A σ * (half v F * σ.forward (pivot v,.F))))
    (hn : gapB b (.wd v) = g → B [.sTm] = -tableMass p x w u s
      (fun σ => A σ * (half v F * σ.forward (pivot v-1,.F))))
    (hdim : 2 ≤ d) (hw : x.P.live w) (ht : pivot v + 1 < x.t)
    (ha : ∀ β : Beta d x.t, ∀ I,
      A (physical x w s β (insert (pivAt x.P w ⟨pivot v,by omega⟩) I)) =
      A (physical x w s β (I.erase (pivAt x.P w ⟨pivot v,by omega⟩)))) :
    tableMass p x w u s (fun σ => A σ * (e * sideSum σ (pivot v) + f * σ.forward (pivot v,.F))) -
      ((chainEvs g b v c (pivot v)).map B).sum =
      interior (⟨b.hi+1+g,c.lo-(g+v.span),
        fun i => tableMass p x w u s (contribution v F A i)⟩,v.s) := by
  let k : Fin x.t := ⟨pivot v,by omega⟩
  have H := table_chain p x w u s hdim hw A k (show 0 < pivot v by omega) ht ha e f
  dsimp only [k] at H
  rw [H,← hc]
  have he : (gapB (.wd v) c = g) ↔ v.s = c.lo - (g+v.span) := by
    simp only [gapB,Item.hi,SC.Phi.Rec.span]
    omega
  have he' : (gapB b (.wd v) = g) ↔ v.s = b.hi+1+g := by
    simp only [gapB,Item.lo]
    omega
  unfold contribution
  simp only [chainEvs,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton,
    hm,SCGen.sum_map_flatMap,List.map_map,Function.comp_def,interior,Orbit.delta,
    show v.s + (pivot v - v.s) = pivot v by omega,
    show v.s - 1 + (pivot v - v.s) = pivot v - 1 by omega]
  rw [List.map_congr_left hd]
  by_cases hR : gapB (.wd v) c = g <;> by_cases hL : gapB b (.wd v) = g <;>
    simp [← he,← he',hR,hL,hp,hn] <;> abel


/-- The run conditions are vacuous for a missing direction. -/
def RunOK (g n : ℕ) (dir : Dir) (a : Option D3.Span) (A : Table d) : Prop :=
  ∀ i b, a = some (i,b) → ∀ β : Beta d x.t, ∃ z,
      Path.Clean x.P (physical x w s β) (along dir i) z
        (fun I => A (physical x w s β I)) (b+n-g) ∧
      ∀ k < b+n-g, Path.Segment x.P (physical x w s β) (along dir i) z
        (fun I => A (physical x w s β I)) k

def pending (dir : Dir) (a : Option D3.Span) (σ : Spins d) : ℝ :=
  (a.map fun z => σ.path z.1 dir).getD 1

def supplied (dir : Dir) (a : Option D3.Span) (o : ROut d) (σ : Spins d) : ℝ :=
  (a.map fun z => outcome dir z.1 z.2 σ o).getD 1

def PairOK (g : ℕ) (b : Item d) (v : WWord d) (c : Item d) (l r : Option D3.Span)
    (A : Table d) : Prop :=
  RunOK x w s g (gapB b (.wd v)) .L l (fun σ => A σ * pending .R r σ) ∧
  ∀ o ∈ oLs g b v l, RunOK x w s g (gapB (.wd v) c) .R r (fun σ => A σ * supplied .L l o σ)

theorem run_append (l r : List (D3.Run d)) (σ : Spins d) :
    (runProduct (l ++ r)).eval σ = (runProduct l).eval σ * (runProduct r).eval σ := by
  simp [runProduct,D3.Factor.eval]
  ring

theorem pair_runs (l r : Option D3.Span) (u v : ROut d) (σ : Spins d) :
    (runProduct ((runEv .L u ++ runEv .R v).filterMap (runEvent l r))).eval σ =
      supplied .L l u σ * supplied .R r v σ := by
  rw [List.filterMap_append,run_append]
  congr 1
  · cases u <;> cases l <;>
      simp [runEv,runEvent,supplied,outcome,runProduct,D3.Factor.eval]
  · cases v <;> cases r <;>
      simp [runEv,runEvent,supplied,outcome,runProduct,D3.Factor.eval]

theorem pair_sum {g : ℕ} (hd : 2 ≤ d) {b c : Item d} {v : WWord d}
    (hl : g ≤ gapB b (.wd v)) (hr : g ≤ gapB (.wd v) c)
    {l r : Option D3.Span} {A : Table d} (he : PairOK x w s g b v c l r A) :
    tableMass p x w u s (fun σ => A σ * pending .L l σ * pending .R r σ) =
      ((pairEvs g b v c l r).map fun es => tableMass p x w u s (fun σ =>
        A σ * (runProduct (es.filterMap (runEvent l r))).eval σ)).sum := by
  have h₁ : tableMass p x w u s (fun σ => A σ * pending .L l σ * pending .R r σ) =
      ((oLs g b v l).map fun o => tableMass p x w u s
        (fun σ => A σ * pending .R r σ * supplied .L l o σ)).sum := by
    cases l with
    | none => simp [pending,supplied,oLs]
    | some a =>
      obtain ⟨i,j⟩ := a
      rw [show (fun σ => A σ * pending .L (some (i,j)) σ * pending .R r σ) =
          (fun σ => A σ * pending .R r σ * σ.path i .L) from funext fun σ =>
            mul_right_comm _ (σ.path i .L) _]
      exact table_run p x w u s (i := i) (dir := .L) (fun σ => A σ * pending .R r σ) hd
        (show g ≤ j + gapB b (.wd v) by omega) (he.1 i j rfl)
  rw [h₁,pairEvs,SCGen.sum_map_flatMap]
  refine congrArg List.sum (List.map_congr_left fun o ho => ?_)
  rw [List.map_map]
  simp only [Function.comp_def,pair_runs]
  have h₂ := he.2 o ho
  rw [show (fun σ => A σ * pending .R r σ * supplied .L l o σ) =
      (fun σ => A σ * supplied .L l o σ * pending .R r σ) from funext fun σ =>
        mul_right_comm _ _ _]
  simp only [← mul_assoc]
  cases r with
  | none => simp [pending,supplied,oRs]
  | some a =>
    obtain ⟨i,j⟩ := a
    exact table_run p x w u s (i := i) (dir := .R) (fun σ => A σ * supplied .L l o σ) hd
      (show g ≤ j + gapB (.wd v) c by omega) (h₂ i j rfl)


def eventRuns (v : WWord d) (es : List (Ev d)) : List (D3.Run d) :=
  match brOf v es with
  | some (.pair _ _ _ l r tail) => tail.filterMap (runEvent l r)
  | _ => []

def eventMass (v : WWord d) (F A : Table d) (es : List (Ev d)) : ℂ :=
  tableMass p x w u s (fun σ => A σ * ((primary v F es).eval σ *
    (runProduct (eventRuns v es)).eval σ))

theorem focus_change (L : Plan d) (ρ : Fin x.t → Fin m)
    {n : ℕ} {a : Replay d x.t} {l : Layer d}
    (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (ha : a ∈ layer L p x w n)
    (hl : replay Q L.block.g p.R (permanents x.P w) (draw w ρ) a = some l)
    (hw : l.work = a.work) {pre post : List (Item d)} {b c : Item d} {v : WWord d}
    (hf : focus l.work = some (pre,b,v,c,post))
    (hk : ∀ r ∈ moves L.block.g l.work, Keeps (l.product r) r.result) :
    let A := outside l (pre ++ [b]) (c :: post)
    changeAt Q L p x w ρ u a =
      tableMass p x w u a.src (fun σ => A σ * (expose v.st (l.free v)).eval σ) -
      ((coreEvs L.block.g b v c).map (eventMass p x w u a.src v (l.free v) A)).sum := by
  intro A
  have he : l.work = (pre ++ [b]) ++ .wd v :: c :: post := by
    simpa using (focus_spec hf).1
  have hu := unf_of_focus hf
  rw [change_live Q L p x w ρ u hl hw hu,mass_table,layer_at l he]
  refine congrArg (fun z : ℂ => tableMass p x w u a.src
    (fun σ => A σ * (expose v.st (l.free v)).eval σ) - z) ?_
  have ha' := hu
  rw [hw] at ha'
  obtain ⟨pr,b',v',c',po,hf',_,_,_,_,hdec⟩ := layer_focus p x L w hr hg ha ha'
  rw [← hw,hf] at hf'
  simp only [Option.some.injEq,Prod.mk.injEq] at hf'
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := hf'
  let decode := fun es => (nw L.block.g b v c es).map fun y =>
    (⟨pre,b,v,c,post,es,y⟩ : Move d)
  have hm : moves L.block.g l.work = (coreEvs L.block.g b v c).filterMap decode := by
    simp only [moves,hf]; rfl
  rw [hm,List.map_filterMap]
  refine congrArg List.sum ?_
  refine List.filterMap_eq_map_iff_forall_eq_some.mpr fun es hes => ?_
  obtain ⟨y,hy⟩ := hdec es hes
  let r : Move d := ⟨pre,b,v,c,post,es,y⟩
  have hd : decode es = some r := by simp [decode,hy,r]
  have hmem : r ∈ moves L.block.g l.work := by rw [hm]; exact List.mem_filterMap.mpr ⟨_,hes,hd⟩
  have hn := move_nd p x hr hg ha ha' (r := r) (hw ▸ hmem)
  simp only [hd,Option.map_some,mass_table,move_eval r hn (hk r hmem)]
  rfl

theorem table_add (B C : Table d) :
    tableMass p x w u s (fun σ => B σ + C σ) =
      tableMass p x w u s B + tableMass p x w u s C := by
  simpa using table_sum p x w u s [B,C] id

/-- W8 packaged for an entire primary row followed by its two run events. -/
theorem event_pair (hd : 2 ≤ d) {g : ℕ} {b c : Item d} {v : WWord d}
    (hl : g ≤ gapB b (.wd v)) (hr : g ≤ gapB (.wd v) c)
    {l r : Option D3.Span} {A F : Table d}
    (ev : Ev d) (B : Table d)
    (he : PairOK x w s g b v c l r B)
    (hpri : ∀ es σ, A σ * (primary v F (ev :: es)).eval σ = B σ)
    (hbr : ∀ es, eventRuns v (ev :: es) = es.filterMap (runEvent l r)) :
    ((pairEvs g b v c l r).map fun es => eventMass p x w u s v F A (ev :: es)).sum =
      tableMass p x w u s (fun σ => B σ * pending .L l σ * pending .R r σ) := by
  rw [pair_sum p x w u s hd hl hr he]
  refine congrArg List.sum (List.map_congr_left fun es _ => ?_)
  unfold eventMass
  rw [hbr]
  refine congrArg _ (funext fun σ => ?_)
  exact (mul_assoc _ _ _).symm.trans (congrArg (· * _) (hpri es σ))

def rawTable (A F : Table d) (v : WWord d) (σ : Spins d) :=
  A σ * (expose v.st F).eval σ

theorem rowD (hd : 2 ≤ d) {g : ℕ} {b c : Item d} {v : WWord d}
    (hl : g ≤ gapB b (.wd v)) (hr : g ≤ gapB (.wd v) c)
    (A F : Table d) {i : ℕ} {flag : FM} (hv : v.st = .U2 i flag) (hm : v.mrk = true)
    (he : PairOK x w s g b v c none (some (i,v.e-i))
      (fun σ => A σ * (outgoing d flag * F σ))) :
    ((coreEvs g b v c).map (eventMass p x w u s v F A)).sum =
      tableMass p x w u s (rawTable A F v) := by
  have hp := event_pair p x w u s hd hl hr (A := A) (F := F) .rowD2 _ he
    (by intro es σ; unfold primary; rw [hv]; simp [D3.Factor.eval])
    (by intro es; unfold eventRuns brOf; rw [hm,hv]; cases flag <;> rfl)
  unfold coreEvs
  rw [hm,hv,List.map_append,List.sum_append,List.map_map]
  simp only [Function.comp_def]
  rw [hp]
  cases flag with
  | F =>
    simp only [List.map_nil,List.sum_nil,zero_add]
    refine congrArg _ (funext fun σ => ?_)
    simp [rawTable,hv,expose,keptForward,keptSides,outgoing,pending,Spins.path,Spins.forward,
      D3.Factor.eval,yInc,fPiv]
    ring
  | M =>
    rw [List.map_map]
    simp only [Function.comp_def,eventMass]
    rw [← table_sum,← table_add]
    refine congrArg _ (funext fun σ => ?_)
    unfold labels
    rw [← Fin.sum_univ_def]
    simp [eventRuns,brOf,rawTable,hv,hm,primary,runProduct,expose,keptForward,keptSides,
      outgoing,pending,Spins.path,Spins.forward,D3.Factor.eval,yInc,fPiv,← mul_sum]
    ring

theorem rowE (hd : 2 ≤ d) {g : ℕ} {b c : Item d} {v : WWord d}
    (hl : g ≤ gapB b (.wd v)) (hr : g ≤ gapB (.wd v) c)
    (A F : Table d) {i : ℕ} {j : Side d} (hv : v.st = .U3 j i) (hm : v.mrk = false)
    (he : PairOK x w s g b v c none (some (i,v.e-i))
      (fun σ => A σ * (outgoing d .M * F σ * σ.side j))) :
    ((coreEvs g b v c).map (eventMass p x w u s v F A)).sum =
      tableMass p x w u s (rawTable A F v) := by
  have hp := event_pair p x w u s hd hl hr (A := A) (F := F) .rowE2 _ he
    (by intro es σ; unfold primary; rw [hv]; simp [D3.Factor.eval])
    (by intro es; unfold eventRuns brOf; rw [hm,hv])
  unfold coreEvs
  rw [hm,hv,List.map_append,List.sum_append,List.map_map,List.map_map]
  simp only [Function.comp_def]
  rw [hp]
  simp only [eventMass]
  rw [← table_sum,← table_add]
  refine congrArg _ (funext fun σ => ?_)
  unfold labels
  rw [← Fin.sum_univ_def]
  simp [eventRuns,brOf,rawTable,hv,hm,primary,runProduct,expose,keptForward,keptSides,
    outgoing,pending,Spins.path,Spins.forward,D3.Factor.eval,yInc,fPiv,← mul_sum]
  ring


def ChainClean (g : ℕ) (b c : Item d) (v : WWord d) (A : Table d) (e f : ℝ) :=
  ∀ a ∈ sdProducts d, a.1.length < 2 →
    let r := sdRuns v (pivot v) a
    PairOK x w s g b v c r.1 r.2
      (fun σ => A σ * (chain (pivot v) e f [.sD a.1 a.2.1 a.2.2]).eval σ)

theorem event_sd {g : ℕ} (hd : 2 ≤ d) {b c : Item d} {v : WWord d}
    {F A : Table d} (e f : ℝ) (ev : Ev d)
    (hl : g ≤ gapB b (.wd v)) (hr : g ≤ gapB (.wd v) c)
    (hs : ChainClean x w s g b c v A e f)
    (hpri : ∀ es, primary v F (ev :: es) = chain (pivot v) e f es)
    (hbr : ∀ es, brOf v (ev :: es) = chBr v [ev] (pivot v) es)
    (a : Choice d) (ha : a ∈ sdProducts d) :
    ((sdEvs g b v c (pivot v) a).map fun es =>
      eventMass p x w u s v F A (ev :: .sD a.1 a.2.1 a.2.2 :: es)).sum =
    tableMass p x w u s (fun σ => A σ *
      ((chain (pivot v) e f [.sD a.1 a.2.1 a.2.2]).eval σ * outward σ (pivot v) a)) := by
  by_cases hn : a.1.length < 2
  · have h₁ := pair_sum p x w u s hd hl hr (hs a ha hn)
    have hp : ∀ σ, outward σ (pivot v) a =
        pending .L (sdRuns v (pivot v) a).1 σ * pending .R (sdRuns v (pivot v) a).2 σ := by
      intro σ
      rcases a with ⟨_ | ⟨i,_ | ⟨j,js⟩⟩,bk,fw⟩ <;> cases bk <;>
        simp [outward,pending,sdRuns] at hn ⊢
    have hv : sdEvs g b v c (pivot v) a =
        pairEvs g b v c (sdRuns v (pivot v) a).1 (sdRuns v (pivot v) a).2 := by
      rcases a with ⟨_ | ⟨i,_ | ⟨j,js⟩⟩,bk,fw⟩ <;> simp [sdEvs] at hn ⊢
    rw [hv]
    refine Eq.trans ?_ (h₁.symm.trans ?_)
    · refine congrArg List.sum (List.map_congr_left fun es _ => ?_)
      unfold eventMass eventRuns
      rw [hpri,hbr]
      have ht : chBr v [ev] (pivot v) (.sD a.1 a.2.1 a.2.2 :: es) =
          some (.pair [ev,.sD a.1 a.2.1 a.2.2] [] (sdSides (pivot v) a)
            (sdRuns v (pivot v) a).1 (sdRuns v (pivot v) a).2 es) := by
        rcases a with ⟨_ | ⟨i,_ | ⟨j,js⟩⟩,bk,fw⟩ <;> first | rfl | simp at hn
      rw [ht]
      refine congrArg _ (funext fun σ => ?_)
      exact (mul_assoc _ _ _).symm
    · refine congrArg _ (funext fun σ => ?_)
      simp only [hp,mul_assoc]
  · rcases a with ⟨_ | ⟨i,_ | ⟨j,js⟩⟩,bk,fw⟩
    · simp at hn
    · simp at hn
    simp only [sdEvs,List.map_singleton,List.sum_singleton,eventMass,eventRuns,hpri,hbr]
    simp [chBr,runProduct,D3.Factor.eval,outward]

theorem table_neg (A : Table d) : tableMass p x w u s (fun σ => -A σ) =
    -tableMass p x w u s A := by
  simpa [tableMass] using table_sub p x w u s (fun _ => 0) A

theorem scalar_event {g : ℕ} (hd : 2 ≤ d) {b c : Item d} {v : WWord d}
    {F A : Table d} (e f : ℝ) (ev : Ev d)
    (hl : b.hi + g < v.s) (hr : v.e + g < c.lo)
    (h₁ : v.s ≤ pivot v) (h₂ : pivot v ≤ v.e)
    (hc : half v F = (f + ((d:ℝ)-1)*e) / 2)
    (hs : ChainClean x w s g b c v A e f)
    (hpri : ∀ es, primary v F (ev :: es) = chain (pivot v) e f es)
    (hbr : ∀ es, brOf v (ev :: es) = chBr v [ev] (pivot v) es)
    (hw : x.P.live w) (ht : pivot v + 1 < x.t)
    (ha : ∀ β : Beta d x.t, ∀ I,
      A (physical x w s β (insert (pivAt x.P w ⟨pivot v,by omega⟩) I)) =
      A (physical x w s β (I.erase (pivAt x.P w ⟨pivot v,by omega⟩)))) :
    tableMass p x w u s (fun σ => A σ * (e * sideSum σ (pivot v) + f * σ.forward (pivot v,.F))) -
      ((chainEvs g b v c (pivot v)).map fun es => eventMass p x w u s v F A (ev :: es)).sum =
      interior (⟨b.hi+1+g,c.lo-(g+v.span),
        fun i => tableMass p x w u s (contribution v F A i)⟩,v.s) := by
  have hl' : g ≤ gapB b (.wd v) := by simp only [gapB,Item.lo]; omega
  have hr' : g ≤ gapB (.wd v) c := by simp only [gapB,Item.hi]; omega
  refine chain_balance p x w u s b c v F A e f
    (fun es => eventMass p x w u s v F A (ev :: es)) hl hr h₁ h₂ hc ?_
    (event_sd p x w u s hd e f ev hl' hr' hs hpri hbr) ?_ ?_ hd hw ht ha
  · simp [eventMass,eventRuns,hpri,hbr,chBr,runProduct,D3.Factor.eval]
  · intro _
    simp [eventMass,eventRuns,hpri,hbr,chBr,runProduct,D3.Factor.eval,hc,chain]
  · intro _
    rw [← table_neg]
    simp [eventMass,eventRuns,hpri,hbr,chBr,runProduct,D3.Factor.eval,hc,chain]

end Laws

section Window

open D3
variable {x : Instc d} {w : Word d x.t} {s : Source d x.t}
    {g : ℕ} {b c : Item d} {v : WWord d}

/-- All indices strictly between the blockers can be used for a run. -/
structure Clear (x : Instc d) (w : Word d x.t) (g : ℕ) (b : Item d) (v : WWord d)
    (c : Item d) : Prop where
  size : 2 ≤ g
  left : b.hi + g < v.s
  right : v.e + g < c.lo
  ends : c.lo ≤ x.t
  free : ∀ i, b.hi < i → i < c.lo → i ∉ permanents x.P w

theorem Clear.trackL (h : Clear x w g b v c) {i : ℕ} (h₁ : v.s ≤ i) (h₂ : i ≤ v.e) :
    Track x w .L i (i-v.s+gapB b (.wd v)-g) := by
  obtain ⟨hg,hl,hr,ht,hf⟩ := h
  simp only [gapB,Item.lo]
  refine ⟨fun j hj => ?_,fun _ => ?_,fun j hj => ?_⟩
  · simp only [along]; omega
  · omega
  · apply hf <;> simp only [along] <;> omega

theorem Clear.trackR (h : Clear x w g b v c) {i : ℕ} (h₁ : v.s ≤ i) (h₂ : i ≤ v.e) :
    Track x w .R i (v.e-i+gapB (.wd v) c-g) := by
  obtain ⟨hg,hl,hr,ht,hf⟩ := h
  simp only [gapB,Item.hi]
  refine ⟨fun j hj => ?_,by simp,fun j hj => ?_⟩
  · simp only [along]; omega
  · apply hf <;> simp only [along] <;> omega

theorem runOK_of_track (hw : x.P.live w) {i n k : ℕ} {dir : Dir} {A : Table d}
    (h : Track x w dir i (k+n-g)) (ha : Track.Omits dir i (k+n-g) A) :
    RunOK x w s g n dir (some (i,k)) A := by
  rintro j b he β
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj he)
  exact ⟨_,h.clean hw s β ha,fun _ hk => h.segment hw s β ha hk⟩

theorem outcome_left (σ τ : Spins d) (i k : ℕ) (o : ROut d)
    (hz : σ.z = τ.z) (ha : ∀ j ≤ i, σ.a j = τ.a j) :
    outcome .L i k σ o = outcome .L i k τ o := by
  have e (j : ℕ) : σ.a (i-j) = τ.a (i-j) := ha _ (by omega)
  have f (j : ℕ) : σ.a (i-j-1) = τ.a (i-j-1) := ha _ (by omega)
  have bl : σ.blocked = τ.blocked := by
    funext j
    exact decide_eq_decide.mpr (by rw [hz])
  cases o with
  | none => rfl
  | succ n y =>
    obtain ⟨a,j⟩ := y
    simp only [outcome_succ,Path.integrated,Path.spins,bl,successTail,Spins.side,
      along,hz,e]
  | exh n =>
    simp only [outcome,runProduct,D3.Factor.eval,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,List.flatMap_cons,List.flatMap_nil,Run.retained,Option.toList,Run.multiplier,
      Run.pattern,Run.integrated,Run.pos,bl,Spins.path,ha i le_rfl,e,f,if_true]
    simp

theorem pairOK_of_omits (hw : x.P.live w) (h : Clear x w g b v c)
    {l r : Option D3.Span} {A : Table d}
    (hl : ∀ i k, l = some (i,k) → v.s ≤ i ∧ i ≤ v.e ∧ k = i-v.s ∧
      Track.Omits .L i (k+gapB b (.wd v)-g) A)
    (hr : ∀ i k, r = some (i,k) → v.s ≤ i ∧ i ≤ v.e ∧ k = v.e-i ∧
      Track.Omits .R i (k+gapB (.wd v) c-g) A)
    (hord : ∀ i a j z, l = some (i,a) → r = some (j,z) → i ≤ j) :
    PairOK x w s g b v c l r A := by
  constructor
  · intro i k he
    obtain ⟨h₁,h₂,rfl,ho⟩ := hl i k he
    suffices RunOK x w s g (gapB b (.wd v)) .L (some (i,i-v.s))
        (fun σ => A σ * pending .R r σ) from this i _ rfl
    apply runOK_of_track hw (h.trackL h₁ h₂)
    intro σ τ hz ha
    dsimp only
    rw [ho σ τ hz ha]
    cases e : r with
    | none => rfl
    | some a =>
      obtain ⟨j,z⟩ := a
      have hle := hord _ _ _ _ he e
      have hx := h.left
      have ej := ha j (by intro u hu; simp only [along]; omega)
      have ej' := ha (j+1) (by intro u hu; simp only [along]; omega)
      simp [pending,Spins.path,ej,ej']
  · intro o _ j z he
    obtain ⟨h₁,h₂,rfl,ho⟩ := hr j z he
    suffices RunOK x w s g (gapB (.wd v) c) .R (some (j,v.e-j))
        (fun σ => A σ * supplied .L l o σ) from this j _ rfl
    apply runOK_of_track hw (h.trackR h₁ h₂)
    intro σ τ hz ha
    dsimp only
    rw [ho σ τ hz ha]
    cases e : l with
    | none => rfl
    | some a =>
      obtain ⟨i,k⟩ := a
      have hle := hord _ _ _ _ e he
      change A τ * outcome .L i k σ o = A τ * outcome .L i k τ o
      rw [outcome_left σ τ i k o hz (by intro q hq; apply ha; intro u hu; simp only [along]; omega)]

end Window

end P3

end CritFPTAS.CA1V2J
end
