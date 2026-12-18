import CriticalCounting.Walks.Prop31.Away.ProbeSum

/-!
# Away/ProbeGreen: the Green classes of a probe (B4.3.2, eq:markers)

Lane L14 (paper §9.3, blueprint B4.3.2, review R-B4b). Paper (§9.3):

> Probes reaching `v` at or before first failure cost at most `τ_0` per recursion by the stopping
> rule. On either recursion the remaining first failures have mass at most a constant times
>   `K(y,D) + K(y,A_χ) + Σ_z K(y,z) J_z + r_s(γ) + q_p(y)`.                        (eq:markers)
> Here `r_j(ξ)` denotes the probability in (eq:hazard) for `R_0+1` steps. [...] The quantity
> `q_p(y)` is the sum of `d^{-|π|}` over simple paths from `y` of length at most `R_0+1` avoiding
> `v`, stopped at their first visit to a pivot of `p` strictly before `v`.

## Objects
* `Kle H d R y z = G_{≤R}(y,z) = Σ_{j ≤ R} G_j(y,z)` in the graph `H` (`K` of the paper with
  `R = R_0`; L13's `shortG G d W R₀ y v` is `Kle (onSet G W) d R₀ y v` by definition).
* `QPath Pp v l`: the head-first simple path `l` avoids `v`, ends in `Pp` and visits `Pp` only at
  its end; `qp H d Pp v W y = Σ_{j ≤ W} Σ_{l ∈ spaths H j y, QPath} d^{-j}` (`= q_p(y)` with
  `W = R_0 + 1` and `Pp` the strict-prefix pivots of `p`).

## Results (one depth `t` at a time)
* `sum_C3_le`: arrivals at `v` cost `≤ G_{T, t+1}(y, v)` for any `T ⊇ S ∪ {v}`;
* `sum_C4_le`: fresh arrivals at a plain deletion `z` cost `≤ G_{t+1}(y, z)` in `G[S_*]`;
* `sum_C5_le`: arrivals at an outer pivot cost `≤` the `q_p` weight of length `t+1`;
* `sum_C6_le`: fresh arrivals next to an outer pivot cost `≤ d ×` the `q_p` weight of length `t+2`
  (append the edge to the pivot).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalCounting.Walks.Prop31.Away

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Scale
  CriticalCounting.HardCore.Walk CriticalCounting.HardCore.Geometry CriticalCounting.Walks.Prop31.Geom

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

/-! ### `K = G_{≤R}` and `q_p` -/

/-- `G_{≤R}(y, z)` in the graph `H`. -/
def Kle (H : SimpleGraph V) [DecidableRel H.Adj] (d R : ℕ) (y z : V) : ℝ :=
  ∑ j ∈ range (R + 1), greenJ H d j y z

/-- A path of `q_p`: avoids `v`, ends in `Pp`, and visits `Pp` only at its end. -/
def QPath (Pp : Finset V) (v : V) (l : List V) : Prop :=
  v ∉ l ∧ (∃ z ∈ Pp, l.head? = some z) ∧ ∀ z ∈ l.tail, z ∉ Pp

/-- The `q_p` weight of the paths of length `j` from `y`. -/
def qpJ (H : SimpleGraph V) [DecidableRel H.Adj] (d : ℕ) (Pp : Finset V) (v : V) (j : ℕ)
    (y : V) : ℝ :=
  ∑ l ∈ spaths H j y, if QPath Pp v l then ((d : ℝ) ^ j)⁻¹ else 0

/-- `q_p(y)` with window `W`. -/
def qp (H : SimpleGraph V) [DecidableRel H.Adj] (d : ℕ) (Pp : Finset V) (v : V) (W : ℕ)
    (y : V) : ℝ :=
  ∑ j ∈ range (W + 1), qpJ H d Pp v j y

lemma Kle_nonneg (H : SimpleGraph V) [DecidableRel H.Adj] (R : ℕ) (y z : V) :
    0 ≤ Kle H d R y z := sum_nonneg fun _ _ => greenJ_nonneg _ _ _

lemma qpJ_nonneg (H : SimpleGraph V) [DecidableRel H.Adj] (Pp : Finset V) (v : V) (j : ℕ)
    (y : V) : 0 ≤ qpJ H d Pp v j y :=
  sum_nonneg fun _ _ => by split_ifs <;> positivity

lemma qp_nonneg (H : SimpleGraph V) [DecidableRel H.Adj] (Pp : Finset V) (v : V) (W : ℕ)
    (y : V) : 0 ≤ qp H d Pp v W y := sum_nonneg fun _ _ => qpJ_nonneg _ _ _ _ _

lemma one_le_Kle (H : SimpleGraph V) [DecidableRel H.Adj] (R : ℕ) (y : V) :
    1 ≤ Kle H d R y y := by
  unfold Kle
  rw [sum_range_succ']
  have h0 : greenJ H d 0 y y = 1 := by
    simp only [greenJ, spaths, ext_zero, sum_singleton, List.head?_cons, pow_zero, inv_one,
      if_true]
  rw [h0]
  linarith [sum_nonneg fun j (_ : j ∈ range R) => greenJ_nonneg (G := H) (d := d) (j + 1) y y]

/-- One more step on a simple path. -/
lemma cons_mem_spaths {H : SimpleGraph V} [DecidableRel H.Adj] {j : ℕ} {y a u : V}
    {l : List V} (hl : l ∈ spaths H j y) (ha : l.head? = some a) (hau : H.Adj a u)
    (hu : u ∉ l) : u :: l ∈ spaths H (j + 1) y := by
  rw [spaths, ext_succ, mem_biUnion]
  refine ⟨l, hl, ?_⟩
  cases l with
  | nil => simp at ha
  | cons b l' =>
    simp only [List.head?_cons, Option.some.injEq] at ha
    subst ha
    exact mem_step.2 ⟨b, l', u, rfl, hau, hu, rfl⟩

/-- Weighted sums over the positions of one depth, along an injection into lists. -/
lemma sum_pos_le {t : ℕ} {Q : Word d t → Fin d → Prop} (φ : Word d t → Fin d → List V)
    (tgt : Finset (List V)) (wt : List V → ℝ) (c₀ : ℝ)
    (hinj : ∀ w k w' k', Q w k → Q w' k' → φ w k = φ w' k' → w = w' ∧ k = k')
    (hmap : ∀ w k, Q w k → φ w k ∈ tgt) (hwt : ∀ w k, Q w k → c₀ ≤ wt (φ w k))
    (hpos : ∀ l ∈ tgt, 0 ≤ wt l) :
    ∑ w : Word d t, ∑ k : Fin d, (if Q w k then c₀ else 0) ≤ ∑ l ∈ tgt, wt l := by
  rw [← Fintype.sum_prod_type' (f := fun w k => if Q w k then c₀ else 0), ← sum_filter]
  refine sum_le_sum_of_injOn' (fun p => φ p.1 p.2) ?_ ?_ ?_ hpos
  · rintro ⟨w, k⟩ h ⟨w', k'⟩ h' he
    obtain ⟨rfl, rfl⟩ := hinj w k w' k' (mem_filter.1 h).2 (mem_filter.1 h').2 he
    rfl
  · rintro ⟨w, k⟩ h; exact hmap w k (mem_filter.1 h).2
  · rintro ⟨w, k⟩ h; exact hwt w k (mem_filter.1 h).2

variable (P : PortNumbering G d)

section Classes

variable {S Sst : Finset V} {y pr : V} {ι : Fin (d + 1)} {r : List V} {Pp : Finset V} {v : V}

/-- The visited vertices of a probe word, after the root. -/
def eOf (y pr : V) (ι : Fin (d + 1)) (t : ℕ) (w : Word d t) : List V :=
  (Geom.nomPath P y ι pr t w).take t

lemma eOf_eq {t : ℕ} {w : Word d t} {s₁ : V × Fin (d + 1)} {e : List V}
    (hn : Geom.nomW P y ι pr t w = some (s₁, e ++ [y, pr])) (he : e.length = t) :
    eOf P y pr ι t w = e := by
  simp [eOf, Geom.nomPath, hn, ← he]

/-- Positions are determined by the visited vertices and the arrival. -/
lemma pos_inj (hinj : PortInj P) (hy : y ∈ S) (hpr : P.nbr y ι = some pr) (hprS : pr ∉ S)
    {t : ℕ} {w w' : Word d t} {k k' : Fin d} {s₁ s₂ : HState V d} {u : V}
    (h₁ : P.runF ⟨S, y, ι⟩ t w = some s₁) (h₂ : P.runF ⟨S, y, ι⟩ t w' = some s₂)
    (hk₁ : P.slotNbr s₁ k = some u) (hk₂ : P.slotNbr s₂ k' = some u)
    (he : eOf P y pr ι t w = eOf P y pr ι t w') : w = w' ∧ k = k' := by
  obtain ⟨e, hn, hl, -⟩ := live_data P hy hpr hprS h₁
  obtain ⟨e', hn', hl', -⟩ := live_data P hy hpr hprS h₂
  rw [eOf_eq P hn hl, eOf_eq P hn' hl'] at he
  have hw := probe_inj P hinj hn hn' he
  subst hw
  rw [h₁] at h₂; cases h₂
  exact ⟨rfl, slot_inj P hinj hk₁ hk₂⟩

/-- The probe path with its arrival, in a graph `G[T]` with `T ⊇ S`. -/
lemma arrive_mem_spaths {T : Finset V} (hST : S ⊆ T) (hy : y ∈ S) (hpr : P.nbr y ι = some pr)
    (hprS : pr ∉ S) {t : ℕ} {w : Word d t} {k : Fin d} {s' : HState V d} {u : V}
    (h : P.runF ⟨S, y, ι⟩ t w = some s') (hk : P.slotNbr s' k = some u) (huT : u ∈ T)
    (hu : u ∉ eOf P y pr ι t w ++ [y]) :
    u :: (eOf P y pr ι t w ++ [y]) ∈ spaths (Geom.onSet G T) (t + 1) y ∧
      ∀ z ∈ eOf P y pr ι t w ++ [y], z ∈ S := by
  obtain ⟨e, hn, hl, hnd, hch, heS, hhead, -⟩ := live_data P hy hpr hprS h
  rw [eOf_eq P hn hl] at hu ⊢
  have hsp := probe_mem_spaths hST hy hl hnd hch heS
  have hxS : s'.x ∈ S := by
    have : s'.x ∈ e ++ [y] := List.mem_of_mem_head? hhead
    rcases List.mem_append.1 this with h1 | h1
    · exact heS _ h1
    · simp at h1; rw [h1]; exact hy
  refine ⟨cons_mem_spaths hsp hhead ⟨(P.adj_iff _ _).2 ⟨_, hk⟩, hST hxS, huT⟩ hu, ?_⟩
  intro z hz
  rcases List.mem_append.1 hz with h1 | h1
  · exact heS _ h1
  · simp at h1; rw [h1]; exact hy

/-- `e ++ [y] ⊆ Lst`. -/
lemma eOf_sub_lst (hy : y ∈ S) (hpr : P.nbr y ι = some pr) (hprS : pr ∉ S) {t : ℕ}
    {w : Word d t} {s' : HState V d} (h : P.runF ⟨S, y, ι⟩ t w = some s') {z : V}
    (hz : z ∈ eOf P y pr ι t w ++ [y]) : z ∈ Lst P y pr ι (y :: pr :: r) t w := by
  obtain ⟨e, hn, hl, -, -, -, hL, -⟩ := lst_data (r := r) P hy hpr hprS h
  rw [eOf_eq P hn hl] at hz
  rw [hL]
  rcases List.mem_append.1 hz with h1 | h1
  · exact List.mem_append_left _ h1
  · simp at h1; simp [h1]

/-- The visited vertices of a live probe word are alive. -/
lemma eOf_mem_S (hy : y ∈ S) (hpr : P.nbr y ι = some pr) (hprS : pr ∉ S) {t : ℕ}
    {w : Word d t} {s' : HState V d} (h : P.runF ⟨S, y, ι⟩ t w = some s') {z : V}
    (hz : z ∈ eOf P y pr ι t w ++ [y]) : z ∈ S := by
  obtain ⟨e, hn, hl, -, -, heS, -⟩ := live_data P hy hpr hprS h
  rw [eOf_eq P hn hl] at hz
  rcases List.mem_append.1 hz with h1 | h1
  · exact heS _ h1
  · simp at h1; rw [h1]; exact hy

lemma inv_pow_succ' {x : ℝ} (t : ℕ) : (x⁻¹) ^ (t + 1) = (x ^ (t + 1))⁻¹ := (inv_pow x _)

/-- **Arrivals at `v`** cost at most `G_{T, t+1}(y, v)` (`T ⊇ S ∪ {v}`, `v ∉ S`). -/
theorem sum_C3_le (hinj : PortInj P) (hy : y ∈ S) (hpr : P.nbr y ι = some pr) (hprS : pr ∉ S)
    {T : Finset V} (hST : S ⊆ T) (hvT : v ∈ T) (hvS : v ∉ S) (t : ℕ) :
    ∑ w : Word d t, ∑ k : Fin d, (if C3 P S y ι v t w k then ((d : ℝ)⁻¹) ^ (t + 1) else 0)
      ≤ greenJ (Geom.onSet G T) d (t + 1) y v := by
  refine sum_pos_le (fun w _ => v :: (eOf P y pr ι t w ++ [y])) _
    (fun l => if l.head? = some v then ((d : ℝ) ^ (t + 1))⁻¹ else 0) _ ?_ ?_ ?_
    (fun _ _ => by split_ifs <;> positivity)
  · rintro w k w' k' ⟨s₁, h₁, hk₁⟩ ⟨s₂, h₂, hk₂⟩ he
    simp only [List.cons.injEq] at he
    exact pos_inj P hinj hy hpr hprS h₁ h₂ hk₁ hk₂ (List.append_cancel_right he.2)
  · rintro w k ⟨s₁, h₁, hk₁⟩
    exact (arrive_mem_spaths P hST hy hpr hprS h₁ hk₁ hvT
      fun hm => hvS (eOf_mem_S P hy hpr hprS h₁ hm)).1
  · intro w k _
    simp [inv_pow_succ']

/-- **Fresh arrivals at a plain deletion `z`** cost at most `G_{t+1}(y, z)` in `G[S_*]`. -/
theorem sum_C4_le (hinj : PortInj P) (hSS : S ⊆ Sst) (hy : y ∈ S) (hpr : P.nbr y ι = some pr)
    (hprS : pr ∉ S) (z : V) (t : ℕ) :
    ∑ w : Word d t, ∑ k : Fin d,
        (if C4 P S Sst y pr ι (y :: pr :: r) z t w k then ((d : ℝ)⁻¹) ^ (t + 1) else 0)
      ≤ greenJ (Geom.onSet G Sst) d (t + 1) y z := by
  refine sum_pos_le (fun w _ => z :: (eOf P y pr ι t w ++ [y])) _
    (fun l => if l.head? = some z then ((d : ℝ) ^ (t + 1))⁻¹ else 0) _ ?_ ?_ ?_
    (fun _ _ => by split_ifs <;> positivity)
  · rintro w k w' k' ⟨s₁, h₁, hk₁, -⟩ ⟨s₂, h₂, hk₂, -⟩ he
    simp only [List.cons.injEq] at he
    exact pos_inj P hinj hy hpr hprS h₁ h₂ hk₁ hk₂ (List.append_cancel_right he.2)
  · rintro w k ⟨s₁, h₁, hk₁, hzS, hzL⟩
    exact (arrive_mem_spaths P hSS hy hpr hprS h₁ hk₁ hzS
      fun hm => hzL (eOf_sub_lst P hy hpr hprS h₁ hm)).1
  · intro w k _
    simp [inv_pow_succ']

/-- **Arrivals at an outer pivot** cost at most the `q_p` weight of length `t + 1`. -/
theorem sum_C5_le (hinj : PortInj P) (hSS : S ⊆ Sst) (hy : y ∈ S) (hpr : P.nbr y ι = some pr)
    (hprS : pr ∉ S) (hPp : Pp ⊆ Sst) (hPpS : ∀ z ∈ Pp, z ∉ S) (hvPp : v ∉ Pp) (hvS : v ∉ S)
    (t : ℕ) :
    ∑ w : Word d t, ∑ k : Fin d, (if C5 P S y ι Pp t w k then ((d : ℝ)⁻¹) ^ (t + 1) else 0)
      ≤ qpJ (Geom.onSet G Sst) d Pp v (t + 1) y := by
  refine sum_pos_le (fun w k => uAt P S y ι ⟨t, (w, k)⟩ :: (eOf P y pr ι t w ++ [y])) _
    (fun l => if QPath Pp v l then ((d : ℝ) ^ (t + 1))⁻¹ else 0) _ ?_ ?_ ?_
    (fun _ _ => by split_ifs <;> positivity)
  · rintro w k w' k' ⟨s₁, u₁, h₁, hk₁, -⟩ ⟨s₂, u₂, h₂, hk₂, -⟩ he
    simp only [List.cons.injEq] at he
    rw [uAt_eq P (a := ⟨t, (w, k)⟩) h₁ hk₁, uAt_eq P (a := ⟨t, (w', k')⟩) h₂ hk₂] at he
    obtain ⟨rfl, he⟩ := he
    exact pos_inj P hinj hy hpr hprS h₁ h₂ hk₁ hk₂ (List.append_cancel_right he)
  · rintro w k ⟨s₁, u, h₁, hk₁, huP⟩
    rw [uAt_eq P (a := ⟨t, (w, k)⟩) h₁ hk₁]
    exact (arrive_mem_spaths P hSS hy hpr hprS h₁ hk₁ (hPp huP)
      fun hm => hPpS u huP (eOf_mem_S P hy hpr hprS h₁ hm)).1
  · rintro w k ⟨s₁, u, h₁, hk₁, huP⟩
    rw [uAt_eq P (a := ⟨t, (w, k)⟩) h₁ hk₁]
    have hq : QPath Pp v (u :: (eOf P y pr ι t w ++ [y])) := by
      refine ⟨?_, ⟨u, huP, rfl⟩, fun z hz hzP => hPpS z hzP (eOf_mem_S P hy hpr hprS h₁ hz)⟩
      intro hm
      rcases List.mem_cons.1 hm with h | h
      · exact hvPp (by rw [h]; exact huP)
      · exact hvS (eOf_mem_S P hy hpr hprS h₁ h)
    simp [hq, inv_pow_succ']

/-- The pivot next to a class-`C6` arrival. -/
def c6At (y : V) (Pp : Finset V) (u : V) : V := if h : ∃ c ∈ Pp, G.Adj u c then h.choose else y

/-- **Fresh arrivals next to an outer pivot** cost at most `d ×` the `q_p` weight of length
`t + 2` (append the edge to the pivot). -/
theorem sum_C6_le (hinj : PortInj P) (hSS : S ⊆ Sst) (hy : y ∈ S) (hpr : P.nbr y ι = some pr)
    (hprS : pr ∉ S) (hPp : Pp ⊆ Sst) (hPpS : ∀ z ∈ Pp, z ∉ S) (hvPp : v ∉ Pp) (hvS : v ∉ S)
    (hd : 1 ≤ d) (t : ℕ) :
    ∑ w : Word d t, ∑ k : Fin d,
        (if C6 P S Sst y pr ι (y :: pr :: r) Pp v t w k then ((d : ℝ)⁻¹) ^ (t + 1) else 0)
      ≤ d * qpJ (Geom.onSet G Sst) d Pp v (t + 2) y := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  rw [qpJ, mul_sum]
  refine sum_pos_le (fun w k => c6At (G := G) y Pp (uAt P S y ι ⟨t, (w, k)⟩) ::
      uAt P S y ι ⟨t, (w, k)⟩ :: (eOf P y pr ι t w ++ [y])) _
    (fun l => (d : ℝ) * if QPath Pp v l then ((d : ℝ) ^ (t + 2))⁻¹ else 0) _ ?_ ?_ ?_
    (fun _ _ => by split_ifs <;> positivity)
  · rintro w k w' k' ⟨s₁, u₁, h₁, hk₁, -⟩ ⟨s₂, u₂, h₂, hk₂, -⟩ he
    simp only [List.cons.injEq] at he
    rw [uAt_eq P (a := ⟨t, (w, k)⟩) h₁ hk₁, uAt_eq P (a := ⟨t, (w', k')⟩) h₂ hk₂] at he
    obtain ⟨-, rfl, he⟩ := he
    exact pos_inj P hinj hy hpr hprS h₁ h₂ hk₁ hk₂ (List.append_cancel_right he)
  all_goals
    rintro w k ⟨s₁, u, h₁, hk₁, huS, huP, huv, huL, hex⟩
    rw [uAt_eq P (a := ⟨t, (w, k)⟩) h₁ hk₁]
    have hc : c6At (G := G) y Pp u = hex.choose := by simp only [c6At, dif_pos hex]
    obtain ⟨hcP, huc⟩ := hex.choose_spec
    rw [← hc] at hcP huc
    set c := c6At (G := G) y Pp u
    have hrest : ∀ z ∈ eOf P y pr ι t w ++ [y], z ∈ S := fun z hz => eOf_mem_S P hy hpr hprS h₁ hz
    have hsp := (arrive_mem_spaths P hSS hy hpr hprS h₁ hk₁ huS
      fun hm => huL (eOf_sub_lst P hy hpr hprS h₁ hm)).1
    have hq : QPath Pp v (c :: u :: (eOf P y pr ι t w ++ [y])) := by
      refine ⟨?_, ⟨c, hcP, rfl⟩, ?_⟩
      · intro hm
        rcases List.mem_cons.1 hm with h | h
        · exact hvPp (by rw [h]; exact hcP)
        · rcases List.mem_cons.1 h with h' | h'
          · exact huv h'.symm
          · exact hvS (hrest _ h')
      · intro z hz hzP
        rcases List.mem_cons.1 hz with rfl | hm
        · exact huP hzP
        · exact hPpS z hzP (hrest z hm)
  · refine cons_mem_spaths hsp rfl ⟨huc, huS, hPp hcP⟩ ?_
    intro hm
    rcases List.mem_cons.1 hm with h | h
    · exact huP (by rw [← h]; exact hcP)
    · exact hPpS c hcP (hrest c h)
  · simp only [hq, if_true]
    exact le_of_eq (pow_inv_aux hdR.ne' t)

end Classes

end CriticalCounting.Walks.Prop31.Away
