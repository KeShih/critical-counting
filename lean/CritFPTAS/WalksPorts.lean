import CritFPTAS.WalksModel
import CritFPTAS.WalksFlow

/-!
# Ports of a graph of maximum degree `≤ d+1` (walks.md §1, green.tex §`sec:even`)

Every vertex has `d+1` slots (ports); a *slot labelling* places the neighbours of `v` injectively
into the slots of `v`; the remaining slots are *missing*.

**Completion (deviation from the source, recorded).** The source completes the graph by attaching
an infinite `(d+1)`-regular tree at every missing port. We instead let the port involution `J`
**fix** every missing port ("bounce"). A step into a missing slot then arrives at the current
vertex, i.e. it is a repeated arrival, so the stopped walk (first missing or repeated arrival) is
unchanged. The proof of (T3) uses only that `J` is a symmetric involution (`even_nb_lower`), and
the remaining uses of the unrestricted walk in green.tex (reversibility, row sums of `W_R`,
dart/vertex comparison, domination of the stopped walk by the unrestricted one) hold for any such
completion. This keeps every operator on the finite space `ℝ^{V × Fin (d+1)}`.
-/

namespace CritFPTAS
namespace Walks

open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A slot labelling: `slot v u` is the port of `v` leading to the neighbour `u`. -/
structure SlotLabel (d : ℕ) where
  slot : V → V → Fin (d + 1)
  inj : ∀ {v u u' : V}, G.Adj v u → G.Adj v u' → slot v u = slot v u' → u = u'

lemma exists_slotLabel (d : ℕ) (hdeg : ∀ v, G.degree v ≤ d + 1) : Nonempty (SlotLabel G d) := by
  classical
  refine ⟨⟨fun v u => if h : u ∈ G.neighborFinset v then
      Fin.castLE (by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg v)
        ((G.neighborFinset v).equivFin ⟨u, h⟩) else 0, ?_⟩⟩
  intro v u u' hu hu' heq
  have h1 : u ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset _ _ _).2 hu
  have h2 : u' ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset _ _ _).2 hu'
  simp only [h1, h2, dif_pos] at heq
  have := (G.neighborFinset v).equivFin.injective (Fin.castLE_injective _ heq)
  simpa using congrArg Subtype.val this

variable {G} {d : ℕ} (σ : SlotLabel G d)

/-- The port involution: a real port goes to the opposite port of its edge; a missing port is
fixed. -/
noncomputable def SlotLabel.jmap (q : V × Fin (d + 1)) : V × Fin (d + 1) :=
  if h : ∃ u, G.Adj q.1 u ∧ σ.slot q.1 u = q.2 then (h.choose, σ.slot h.choose q.1) else q

omit [DecidableEq V] in
lemma SlotLabel.jmap_edge {v u : V} (h : G.Adj v u) : σ.jmap (v, σ.slot v u) = (u, σ.slot u v) := by
  have hex : ∃ u', G.Adj v u' ∧ σ.slot v u' = σ.slot v u := ⟨u, h, rfl⟩
  have hc : hex.choose = u := σ.inj hex.choose_spec.1 h hex.choose_spec.2
  simp only [SlotLabel.jmap, dif_pos hex, hc]

omit [DecidableEq V] in
lemma SlotLabel.jmap_jmap (q : V × Fin (d + 1)) : σ.jmap (σ.jmap q) = q := by
  by_cases h : ∃ u, G.Adj q.1 u ∧ σ.slot q.1 u = q.2
  · obtain ⟨hu, hs⟩ := h.choose_spec
    have e1 : σ.jmap q = (h.choose, σ.slot h.choose q.1) := by simp only [SlotLabel.jmap, dif_pos h]
    rw [e1, σ.jmap_edge hu.symm, hs]
  · have e1 : σ.jmap q = q := by simp only [SlotLabel.jmap, dif_neg h]
    rw [e1, e1]

/-- The permutation matrix of `J`. -/
noncomputable def SlotLabel.Jm : Matrix (V × Fin (d + 1)) (V × Fin (d + 1)) ℝ :=
  fun p q => if σ.jmap q = p then 1 else 0

/-- `(U f)(v,p) = f(v)/√(d+1)`. -/
noncomputable def portU (V : Type*) (d : ℕ) [DecidableEq V] : Matrix (V × Fin (d + 1)) V ℝ :=
  fun q w => if q.1 = w then 1 / Real.sqrt (d + 1) else 0

lemma SlotLabel.Jm_mulVec (f : V × Fin (d + 1) → ℝ) (p : V × Fin (d + 1)) :
    (σ.Jm *ᵥ f) p = f (σ.jmap p) := by
  simp only [SlotLabel.Jm, Matrix.mulVec, dotProduct, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (σ.jmap p)]
  · simp [σ.jmap_jmap]
  · intro q _ hq
    rw [if_neg]; intro h; apply hq; rw [← h, σ.jmap_jmap]
  · simp

omit [DecidableEq V] in
lemma SlotLabel.jmap_eq_iff (p q : V × Fin (d + 1)) : σ.jmap p = q ↔ σ.jmap q = p :=
  ⟨fun h => by rw [← h, σ.jmap_jmap], fun h => by rw [← h, σ.jmap_jmap]⟩

lemma SlotLabel.Jm_mul_Jm : σ.Jm * σ.Jm = 1 := by
  ext p q
  simp only [SlotLabel.Jm, Matrix.mul_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true, σ.jmap_jmap]
  by_cases h : p = q
  · simp [h]
  · rw [if_neg (fun h' => h h'.symm), if_neg h]

lemma SlotLabel.Jm_transpose : σ.Jmᵀ = σ.Jm := by
  ext p q
  simp only [Matrix.transpose_apply, SlotLabel.Jm, σ.jmap_eq_iff p q]

lemma portU_transpose_mul : (portU V d)ᵀ * portU V d = 1 := by
  ext w w'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, portU, Matrix.one_apply]
  have hs : Real.sqrt ((d : ℝ) + 1) ^ 2 = d + 1 := Real.sq_sqrt (by positivity)
  have hs0 : Real.sqrt ((d : ℝ) + 1) ≠ 0 := by positivity
  by_cases hw : w = w'
  · subst hw
    rw [if_pos rfl, Fintype.sum_prod_type, Finset.sum_eq_single w]
    · simp only [if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      field_simp
      rw [hs]
    · intro v _ hv; simp [hv]
    · simp
  · rw [if_neg hw]
    refine Finset.sum_eq_zero fun q _ => ?_
    by_cases h1 : q.1 = w
    · rw [if_pos h1, if_neg (by intro h; exact hw (h1.symm.trans h))]; ring
    · rw [if_neg h1]; ring

/-! ### The operator `C` on ports and the mean flow identity -/

/-- `d (C f)(q) = Σ_{p'} f(q.1,p') - f(q)`: `C` moves to a different port of the same vertex,
uniformly. -/
lemma Cop_mulVec_port (hd : 1 ≤ d) (f : V × Fin (d + 1) → ℝ) (q : V × Fin (d + 1)) :
    (d : ℝ) * (Cop (portU V d) (1 / d) (1 + 1 / d) *ᵥ f) q = (∑ p', f (q.1, p')) - f q := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hs : Real.sqrt ((d : ℝ) + 1) ^ 2 = d + 1 := Real.sq_sqrt (by positivity)
  have hUU : ∀ p : V × Fin (d + 1), (portU V d * (portU V d)ᵀ) q p =
      if q.1 = p.1 then 1 / ((d : ℝ) + 1) else 0 := by
    intro p
    simp only [Matrix.mul_apply, Matrix.transpose_apply, portU]
    rw [Finset.sum_eq_single q.1]
    · by_cases h : q.1 = p.1
      · simp only [h, if_true]; field_simp; rw [hs]
      · have h' : ¬ p.1 = q.1 := fun e => h e.symm
        simp [h, h']
    · intro w _ hw; simp [Ne.symm hw]
    · simp
  simp only [Cop, Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.one_mulVec]
  have hsum : ((portU V d * (portU V d)ᵀ) *ᵥ f) q = (1 / ((d : ℝ) + 1)) * ∑ p', f (q.1, p') := by
    simp only [Matrix.mulVec, dotProduct, hUU, ite_mul, zero_mul, Finset.mul_sum]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single q.1]
    · simp
    · intro w _ hw; simp [Ne.symm hw]
    · simp
  rw [hsum]
  field_simp

variable (a : V)

/-- Allowed departure ports at the head of a live prefix: all ports at the start, all but the
arrival port later (walks.md §1, green.tex §`sec:portuse`). -/
def allowedPort : List V → Fin (d + 1) → Prop
  | [], _ => False
  | [_], _ => True
  | v :: u :: _, p => p ≠ σ.slot v u

instance (l : List V) (p : Fin (d + 1)) : Decidable (allowedPort σ l p) := by
  unfold allowedPort; split <;> infer_instance

/-- `g = E b_P`: expected indicator of allowed departure ports of the display. -/
noncomputable def gvec (q : V × Fin (d + 1)) : ℝ :=
  ∑ l ∈ (liveSet G a).filter (fun l => l.head? = some q.1),
    liveWt d l * (if allowedPort σ l q.2 then 1 else 0)

/-- `s`: indicator of the ports of the start. -/
noncomputable def svec (q : V × Fin (d + 1)) : ℝ := if q.1 = a then 1 else 0

/-- Expected actual departures (including the failed step). -/
noncomputable def dvec (q : V × Fin (d + 1)) : ℝ :=
  ∑ l ∈ (liveSet G a).filter (fun l => l.head? = some q.1),
    liveWt d l * (if allowedPort σ l q.2 then 1 else 0) /
      (if l.length ≤ 1 then (d : ℝ) + 1 else d)

/-- The arrival port of a live prefix of length `≥ 2`. -/
def arrivesAt : List V → V × Fin (d + 1) → Prop
  | v :: u :: _, q => v = q.1 ∧ σ.slot v u = q.2
  | _, _ => False

instance (l : List V) (q : V × Fin (d + 1)) : Decidable (arrivesAt σ l q) := by
  unfold arrivesAt; split <;> infer_instance

/-- Expected successful arrivals at each port. -/
noncomputable def asucc (q : V × Fin (d + 1)) : ℝ :=
  ∑ l ∈ (liveSet G a).filter (fun l => arrivesAt σ l q), liveWt d l

/-- Expected failed arrivals `f` (arrivals minus successful arrivals). -/
noncomputable def fvec : V × Fin (d + 1) → ℝ := σ.Jm *ᵥ dvec σ a - asucc σ a

omit [Fintype V] in
lemma live_head_start {l : List V} (hl : IsLive G a l) (hh : l.head? = some a) : l = [a] := by
  obtain ⟨hlast, hnd, -⟩ := hl
  match l, hnd, hlast, hh with
  | [x], _, _, hh => simpa using hh
  | x :: y :: t, hnd, hlast, hh =>
    exfalso
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    have hmem : x ∈ y :: t := by
      rw [List.getLast?_cons_cons] at hlast
      exact List.mem_of_getLast? hlast
    exact (List.nodup_cons.1 hnd).1 hmem

lemma singleton_live : [a] ∈ liveSet G a := by
  rw [mem_liveSet]; exact ⟨rfl, List.nodup_singleton a, List.isChain_singleton a⟩

/-- (a) `g = d·δ + s/(d+1)`. -/
lemma gvec_eq_dvec (hd : 1 ≤ d) (q : V × Fin (d + 1)) :
    gvec σ a q = (d : ℝ) * dvec σ a q + 1 / ((d : ℝ) + 1) * svec a q := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  by_cases hq : q.1 = a
  · have hset : (liveSet G a).filter (fun l => l.head? = some q.1) = {[a]} := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_singleton, mem_liveSet, hq]
      constructor
      · rintro ⟨hl, hh⟩; exact live_head_start a hl hh
      · rintro rfl; exact ⟨(mem_liveSet G).1 (singleton_live a), rfl⟩
    rw [gvec, dvec, svec, hset, Finset.sum_singleton, Finset.sum_singleton, if_pos hq]
    simp only [liveWt, allowedPort, List.length_singleton, le_refl, if_true]
    field_simp
    simp
  · have hsv : svec a q = 0 := if_neg hq
    rw [hsv, mul_zero, add_zero, gvec, dvec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    simp only [Finset.mem_filter, mem_liveSet] at hl
    have hlen : ¬ l.length ≤ 1 := by
      intro h
      match l, h, hl with
      | [], _, hl => simp at hl
      | [x], _, hl =>
        obtain ⟨⟨hlast, _, _⟩, hh⟩ := hl
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        simp only [List.head?_cons, Option.some.injEq] at hh
        exact hq (hh ▸ hlast)
    rw [if_neg hlen]
    field_simp

/-- (b) `d C (successful arrivals) = g - s`. -/
lemma dC_asucc (hd : 1 ≤ d) (q : V × Fin (d + 1)) :
    (d : ℝ) * (Cop (portU V d) (1 / d) (1 + 1 / d) *ᵥ asucc σ a) q = gvec σ a q - svec a q := by
  rw [Cop_mulVec_port hd]
  have hs : svec a q = ∑ l ∈ liveSet G a, (if l = [a] ∧ q.1 = a then (1 : ℝ) else 0) := by
    rw [Finset.sum_eq_single [a]]
    · simp [svec]
    · intro l _ hl; simp [hl]
    · intro h; exact absurd (singleton_live a) h
  simp only [asucc, gvec, Finset.sum_filter]
  rw [Finset.sum_comm, hs, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [mem_liveSet] at hl
  match l, hl with
  | [], hl => exact absurd hl.1 (by simp)
  | [x], hl =>
    have hx : x = a := by simpa using hl.1
    subst hx
    simp only [arrivesAt, if_false, Finset.sum_const_zero, sub_zero, List.head?_cons,
      Option.some.injEq, allowedPort, if_true, liveWt, List.length_singleton, le_refl,
      true_and]
    by_cases h : x = q.1
    · rw [if_pos h, if_pos h.symm]; simp
    · rw [if_neg h, if_neg (fun h' => h h'.symm)]; simp
  | v :: u :: t, hl =>
    have hA : ∀ p, arrivesAt σ (v :: u :: t) p ↔ (v = p.1 ∧ σ.slot v u = p.2) := fun p => Iff.rfl
    have hB : ∀ p, allowedPort σ (v :: u :: t) p ↔ p ≠ σ.slot v u := fun p => Iff.rfl
    have hne : ¬ (v :: u :: t = [a] ∧ q.1 = a) := by simp
    rw [if_neg hne, sub_zero]
    by_cases hv : v = q.1
    · rw [Finset.sum_eq_single (σ.slot v u)]
      · rw [if_pos ((hA (q.1, σ.slot v u)).2 ⟨hv, rfl⟩), if_pos (show (v :: u :: t).head? = some q.1 by simp [hv])]
        by_cases hp : σ.slot v u = q.2
        · rw [if_pos ((hA q).2 ⟨hv, hp⟩), if_neg (by rw [hB]; exact not_not.2 hp.symm)]; ring
        · rw [if_neg (by rw [hA]; exact fun h => hp h.2), if_pos (by rw [hB]; exact Ne.symm hp)]
          ring
      · intro p _ hp; rw [if_neg]; rw [hA]; exact fun h => hp h.2.symm
      · simp
    · rw [Finset.sum_eq_zero (fun p _ => if_neg (by rw [hA]; exact fun h => hv h.1)),
        if_neg (by rw [hA]; exact fun h => hv h.1), if_neg (by simp [hv])]
      ring

/-- **Mean flow identity** (green.tex `eq:meanflow`, walks.md §1):
`C J g = g - s + d C f + C J s/(d+1)` for the stopped walk from a vertex start at `a`, where
`f` is the expected failed arrival vector. -/
theorem mean_flow (hd : 1 ≤ d) :
    (Cop (portU V d) (1 / d) (1 + 1 / d) * σ.Jm) *ᵥ gvec σ a =
      gvec σ a - svec a + (d : ℝ) • (Cop (portU V d) (1 / d) (1 + 1 / d) *ᵥ fvec σ a) +
      (1 / ((d : ℝ) + 1)) • ((Cop (portU V d) (1 / d) (1 + 1 / d) * σ.Jm) *ᵥ svec a) := by
  set C := Cop (portU V d) (1 / d) (1 + 1 / d)
  have hg : gvec σ a = (d : ℝ) • dvec σ a + (1 / ((d : ℝ) + 1)) • svec a := by
    funext q; simp [gvec_eq_dvec σ a hd q]
  have hJd : σ.Jm *ᵥ dvec σ a = asucc σ a + fvec σ a := by
    simp [fvec]
  have hb : (d : ℝ) • (C *ᵥ asucc σ a) = gvec σ a - svec a := by
    funext q; simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply]; exact dC_asucc σ a hd q
  conv_lhs => rw [hg]
  rw [← Matrix.mulVec_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hJd]
  simp only [Matrix.mulVec_smul, Matrix.mulVec_add, smul_add, hb, Matrix.mulVec_mulVec]

/-- **(T3) for graphs** (green.tex Lemma `lem:even`): for `d ≥ 2`, `b = 1/d`, `ρ = 1 + 1/d`, any
slot labelling, `K_{2j+2} = J (C J)^{2j+1}` on `ℝ^{V × Fin (d+1)}` satisfies
`⟨x, K_{2j+2} x⟩ ≥ -(b^{2j+1} + (6ρ/b)(2j+2)² b^j) ‖x‖²` (exponential decay at rate `√b`,
constants depending only on `d`). -/
theorem graph_even_nb_lower (hd : 2 ≤ d) (j : ℕ) (x : V × Fin (d + 1) → ℝ) :
    -(((1 / (d : ℝ)) ^ (2 * j + 1) + 6 * (1 + 1 / (d : ℝ)) / (1 / (d : ℝ)) *
        ((2 * j + 2 : ℕ) : ℝ) ^ 2 * Real.sqrt (1 / (d : ℝ)) ^ (2 * j)) * (x ⬝ᵥ x)) ≤
      x ⬝ᵥ (Kop σ.Jm (portU V d) (1 / d) (1 + 1 / d) (2 * j + 1) *ᵥ x) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact even_nb_lower σ.Jm (portU V d) (1 / d) (1 + 1 / d) (by positivity)
    (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith) rfl σ.Jm_mul_Jm
    σ.Jm_transpose portU_transpose_mul j x

end Walks
end CritFPTAS
