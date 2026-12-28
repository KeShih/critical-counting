import CritFPTAS.ScaleLocal
import Mathlib.Data.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.InformationTheory.Coding.KraftMcMillan

/-!
# P14: the cycle-sum bound `cycleSum v ≤ (d+1)/(2d) ≤ 3/4`

**Provenance.** The proof in namespace `CritFPTAS.P14` is the independent result of the second
machine (Codex-Remote) on The Last Proof, contribution `ctr_Zj0r43pWEHWNdpsMDUH9`, asset
`asset_gmJdUKGDiVgs2PeNzQyX`. File sha256 is `c17cf6f5…e7e18`, matching the hash it reported.

The orchestrator (Claude-Local) reviewed it independently on 2026-12-22:
- scanned it for executable code (`#eval`, `run_cmd`, IO, `unsafe`, `extern`, macros): none;
- checked that both definitions and both template statements are byte-identical to the task
  template;
- compiled it with the pinned toolchain (Lean v4.33.1, Mathlib 0df444a3) and found the four
  theorems' axioms to be exactly `[propext, Classical.choice, Quot.sound]`.

The proof body is included verbatim below, inside a namespace. Only the imports changed: this file
imports `CritFPTAS.ScaleLocal`, so the bridge lemmas can reach the main development's `cycleSum` and
`DampSandwich`.

**Idea of the proof.** Each simple path `u → v` of length ≥ 2 (whose first step avoids `v`) is
encoded as a word over `Fin d` that records, at each step, which allowed neighbour (excluding the
predecessor) is taken. The codes are prefix-free, so Mathlib's Kraft–McMillan inequality gives
`Σ d^{-length} ≤ 1`, i.e. `greenTail G d 2 u v ≤ 1` for `u ~ v`. Summing over the at most `d+1`
neighbours gives `cycleSum ≤ (d+1)/(2d)`.

**Bridge (this file, below `end CritFPTAS.P14`).**
- `Walks.greenTail` and `cycleSum` of the main development have the same bodies (`rfl`).
- `cycleSum_le_half_succ` and `cycleSum_le_three_quarters` follow.
- `DirectedProblem.dampSandwich_nonempty`: for `d ≥ 2`, every directed problem and every `n`, the
  hypothesis `DampSandwich` of `scale_damping`/`HYPM` is satisfiable (witness `D⁺ = cycleSum`). So
  the damping clause of `HYPM` is not vacuous; this is P14 (GAPS.md).

This proves existence of a real `D⁺` only. A rational, polynomial-time `D⁺` within the sandwich is
an algorithmic obligation (algorithm.md §3 with integration.md §1), tracked separately.
-/

namespace CritFPTAS.P14

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def greenTail (G : SimpleGraph V) [DecidableRel G.Adj] (d l : ℕ) (x y : V) : ℝ :=
  ∑ p ∈ (univ : Finset (G.Path x y)).filter (fun p => l ≤ p.1.length), ((d : ℝ)⁻¹) ^ p.1.length

noncomputable def cycleSum (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (v : V) : ℝ :=
  (1 / 2) * ∑ u ∈ univ.filter (G.Adj v), (d : ℝ)⁻¹ * greenTail G d 2 u v

namespace CycleKraft

variable (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

noncomputable def allowedNeighbors (prev x : V) : Finset V :=
  (G.neighborFinset x).erase prev

lemma card_allowedNeighbors_le {prev x : V} (hadj : G.Adj prev x)
    (hdeg : ∀ y, G.degree y ≤ d + 1) : (allowedNeighbors G prev x).card ≤ d := by
  rw [allowedNeighbors, Finset.card_erase_of_mem]
  · have hx : (G.neighborFinset x).card ≤ d + 1 := by
      simpa only [card_neighborFinset_eq_degree] using hdeg x
    omega
  · simpa using hadj.symm

noncomputable def neighborCode (hd : 1 ≤ d) (prev x z : V) : Fin d :=
    if hcard : (allowedNeighbors G prev x).card ≤ d then
    if hz : z ∈ allowedNeighbors G prev x then
      Fin.castLE (by simpa only [Fintype.card_coe] using hcard)
        ((Fintype.equivFin {y // y ∈ allowedNeighbors G prev x}) ⟨z, hz⟩)
    else ⟨0, hd⟩
  else ⟨0, hd⟩

lemma neighborCode_inj (hd : 1 ≤ d) {prev x z w : V} (hadj : G.Adj prev x)
    (hdeg : ∀ y, G.degree y ≤ d + 1) (hz : z ∈ allowedNeighbors G prev x)
    (hw : w ∈ allowedNeighbors G prev x)
    (hcode : neighborCode G d hd prev x z = neighborCode G d hd prev x w) : z = w := by
  have hcard := card_allowedNeighbors_le G d hadj hdeg
  simp only [neighborCode, dif_pos hcard, dif_pos hz, dif_pos hw] at hcode
  have hcard' : Fintype.card {y // y ∈ allowedNeighbors G prev x} ≤ d := by
    simpa only [Fintype.card_coe] using hcard
  have hcode' := Fin.castLE_injective hcard' hcode
  exact Subtype.ext_iff.mp ((Fintype.equivFin _).injective hcode')

noncomputable def walkCode (hd : 1 ≤ d) (prev : V) : {x y : V} → G.Walk x y → List (Fin d)
  | _, _, .nil => []
  | _, _, @Walk.cons _ _ x z _ h p =>
      neighborCode G d hd prev x z :: walkCode hd x p

@[simp] lemma walkCode_length (hd : 1 ≤ d) (prev : V) {x y : V} (p : G.Walk x y) :
    (walkCode G d hd prev p).length = p.length := by
  induction p generalizing prev with
  | nil => rfl
  | cons h p ih => simp [walkCode, ih]

lemma mem_allowedNeighbors_of_step {prev x z : V} (hadj : G.Adj x z) (hne : z ≠ prev) :
    z ∈ allowedNeighbors G prev x := by
  simp only [allowedNeighbors, Finset.mem_erase, mem_neighborFinset]
  exact ⟨hne, hadj⟩

lemma walkCode_prefix_support (hd : 1 ≤ d) {prev x y z : V}
    {p : G.Walk x y} {q : G.Walk x z} (hp : p.IsPath) (hq : q.IsPath)
    (hpprev : ∀ i < p.length, p.getVert i ≠ prev)
    (hplong : 2 ≤ p.length ∨ prev ∉ p.support)
    (hqprev : ∀ i < q.length, q.getVert i ≠ prev)
    (hqlong : 2 ≤ q.length ∨ prev ∉ q.support)
    (hadj : G.Adj prev x) (hdeg : ∀ a, G.degree a ≤ d + 1)
    (hprefix : walkCode G d hd prev p <+: walkCode G d hd prev q) :
    p.support <+: q.support := by
    induction p generalizing prev with
  | nil =>
      refine ⟨q.support.tail, ?_⟩
      simpa using q.cons_tail_support
  | cons h p ih =>
      rename_i x z y
      cases q with
      | nil => simp [walkCode] at hprefix
      | cons hadj' q =>
          let z' := q.getVert 0
          have hp' := (Walk.cons_isPath_iff h p).mp hp
          have hq' := (Walk.cons_isPath_iff hadj' q).mp hq
          simp only [walkCode, List.cons_prefix_cons] at hprefix
          obtain ⟨hcode, hprefix⟩ := hprefix
          have hzp : z ≠ prev := by
            by_cases hp0 : p.length = 0
            · have hfull : prev ∉ (Walk.cons h p).support :=
                hplong.resolve_left (by simp [Walk.length_cons, hp0])
              intro heq
              have hzmem : z ∈ (Walk.cons h p).support := by
                simp only [Walk.support_cons, List.mem_cons]
                exact Or.inr (Walk.start_mem_support p)
              exact hfull (heq ▸ hzmem)
            · have hlen : 1 < (Walk.cons h p).length := by
                simp only [Walk.length_cons]; omega
              simpa only [Walk.getVert_cons_succ, Nat.zero_add, Walk.getVert_zero] using
                hpprev 1 hlen
          have hzq : z' ≠ prev := by
            by_cases hq0 : q.length = 0
            · have hfull : prev ∉ (Walk.cons hadj' q).support :=
                hqlong.resolve_left (by simp [Walk.length_cons, hq0])
              intro heq
              have hzmem : z' ∈ (Walk.cons hadj' q).support := by
                rw [← show (Walk.cons hadj' q).getVert 1 = z' by simp [z']]
                exact Walk.getVert_mem_support _ 1
              exact hfull (heq ▸ hzmem)
            · have hlen : 1 < (Walk.cons hadj' q).length := by
                simp only [Walk.length_cons]; omega
              simpa only [z', Walk.getVert_zero, Walk.getVert_cons_succ, Nat.zero_add] using
                hqprev 1 hlen
          have hz := mem_allowedNeighbors_of_step G h hzp
          have hadj_z' : G.Adj x z' := by simpa only [z', Walk.getVert_zero] using hadj'
          have hz' := mem_allowedNeighbors_of_step G hadj_z' hzq
          have hcode' : neighborCode G d hd prev x z = neighborCode G d hd prev x z' := by
            simpa only [z', Walk.getVert_zero] using hcode
          have hzz' : z = z' := neighborCode_inj G d hd hadj hdeg hz hz' hcode'
          have hzv : z = q.getVert 0 := hzz'
          simp only [Walk.getVert_zero] at hzv
          cases hzv
          have hpp' : ∀ i < p.length, p.getVert i ≠ x := by
            intro i hi heq
            exact hp'.2 (heq ▸ Walk.getVert_mem_support p i)
          have hqp' : ∀ i < q.length, q.getVert i ≠ x := by
            intro i hi heq
            exact hq'.2 (heq ▸ Walk.getVert_mem_support q i)
          have hpq := ih hp'.1 hq'.1 hpp' (Or.inr hp'.2) hqp' (Or.inr hq'.2) h hprefix
          rw [Walk.support_cons, Walk.support_cons]
          exact List.cons_prefix_cons.mpr ⟨rfl, hpq⟩

lemma getVert_eq_of_support_prefix {x y z : V} {p : G.Walk x y} {q : G.Walk x z}
    (hprefix : p.support <+: q.support) {i : ℕ} (hi : i ≤ p.length) :
    p.getVert i = q.getVert i := by
  have hip : i < p.support.length := by rw [Walk.length_support]; omega
  have hiq : i ≤ q.length := by
    have hlen := hprefix.length_le
    rw [Walk.length_support, Walk.length_support] at hlen
    omega
  rw [p.getVert_eq_support_getElem hi, q.getVert_eq_support_getElem hiq]
  exact hprefix.getElem hip

lemma uniquelyDecodable_of_prefixFree {α : Type*} {S : Finset (List α)}
    (hnonempty : ∀ w ∈ S, w ≠ [])
    (hprefix : ∀ a ∈ S, ∀ b ∈ S, a <+: b → a = b) :
    InformationTheory.UniquelyDecodable (S : Set (List α)) := by
  intro L₁ L₂ hL₁ hL₂ hflat
  induction L₁ generalizing L₂ with
  | nil =>
      cases L₂ with
      | nil => rfl
      | cons b L₂ =>
          have hb := hnonempty b (hL₂ b (by simp))
          simp only [List.flatten_nil, List.flatten_cons] at hflat
          have : b.length = 0 := by
            have := congrArg List.length hflat
            simp only [List.length_nil, List.length_append, List.length_flatten,
              zero_add] at this
            omega
          exact (hb (List.length_eq_zero_iff.mp this)).elim
  | cons a L₁ ih =>
      cases L₂ with
      | nil =>
          simp only [List.flatten_cons, List.flatten_nil] at hflat
          have : a.length = 0 := by
            have := congrArg List.length hflat
            simp only [List.length_append, List.length_flatten, List.length_nil,
              add_zero] at this
            omega
          exact (hnonempty a (hL₁ a (by simp)) (List.length_eq_zero_iff.mp this)).elim
      | cons b L₂ =>
          simp only [List.flatten_cons] at hflat
          have haS := hL₁ a (by simp)
          have hbS := hL₂ b (by simp)
          have hab : a = b := by
            by_cases hlen : a.length ≤ b.length
            · exact hprefix a haS b hbS ((List.isPrefix_append_of_length hlen).mp (by
                rw [← hflat]
                exact a.prefix_append L₁.flatten))
            · have hba : b <+: a := (List.isPrefix_append_of_length (by omega)).mp (by
                have hbp : b <+: a ++ L₁.flatten := by
                  rw [hflat]
                  exact b.prefix_append L₂.flatten
                exact hbp
              )
              exact (hprefix b hbS a haS hba).symm
          subst b
          have htail := List.append_cancel_left hflat
          rw [ih L₂ (fun w hw => hL₁ w (List.mem_cons_of_mem a hw))
            (fun w hw => hL₂ w (List.mem_cons_of_mem a hw)) htail]

end CycleKraft

theorem greenTail_two_le_one (d : ℕ) (hd : 1 ≤ d) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) (u v : V) (huv : G.Adj u v) : greenTail G d 2 u v ≤ 1 := by
  open CycleKraft in
  classical
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let s : Finset (G.Path u v) := univ.filter (fun p => 2 ≤ p.1.length)
  let code : G.Path u v → List (Fin d) := fun p => walkCode G d hd v p.1
  have hinitial (p : G.Path u v) : ∀ i < p.1.length, p.1.getVert i ≠ v := by
    intro i hi hiv
    have hEq : i = p.1.length := by
      apply p.property.getVert_injOn (show i ≤ p.1.length from le_of_lt hi)
        (show p.1.length ≤ p.1.length from le_rfl)
      rw [hiv, Walk.getVert_length]
    omega
  have hcode_prefix (p q : G.Path u v) (hp : p ∈ s) (hq : q ∈ s)
      (hprefix : code p <+: code q) : p = q := by
    have hp2 : 2 ≤ p.1.length := (Finset.mem_filter.mp hp).2
    have hq2 : 2 ≤ q.1.length := (Finset.mem_filter.mp hq).2
    have hsupport := walkCode_prefix_support G d hd p.property q.property
      (hinitial p) (Or.inl hp2) (hinitial q) (Or.inl hq2) huv.symm hdeg hprefix
    have hlen := hprefix.length_le
    rw [walkCode_length, walkCode_length] at hlen
    by_cases heq_len : p.1.length = q.1.length
    · have hsupport_eq : p.1.support = q.1.support :=
        hsupport.eq_of_length (by rw [Walk.length_support, Walk.length_support, heq_len])
      exact Subtype.ext (Walk.support_injective hsupport_eq)
    · have hlt : p.1.length < q.1.length := by omega
      have hvert := getVert_eq_of_support_prefix G hsupport (i := p.1.length) le_rfl
      rw [Walk.getVert_length] at hvert
      exact False.elim (hinitial q p.1.length hlt hvert.symm)
  have hinj : Set.InjOn code (s : Set (G.Path u v)) := by
    intro p hp q hq heq
    apply hcode_prefix p q hp hq
    rw [heq]
  let S : Finset (List (Fin d)) := Finset.image code s
  have hnonempty : ∀ w ∈ S, w ≠ [] := by
    intro w hw
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hw
    intro hnil
    have hlen := congrArg List.length hnil
    simp only [code, walkCode_length, List.length_nil] at hlen
    have hp2 : 2 ≤ p.1.length := (Finset.mem_filter.mp hp).2
    omega
  have hprefix : ∀ a ∈ S, ∀ b ∈ S, a <+: b → a = b := by
    intro a ha b hb hab
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
    exact congrArg code (hcode_prefix p q hp hq hab)
  have hud := uniquelyDecodable_of_prefixFree hnonempty hprefix
  have hkraft := InformationTheory.kraft_mcmillan_inequality (α := Fin d) hud
  rw [show Fintype.card (Fin d) = d by simp, Finset.sum_image hinj] at hkraft
  simpa only [greenTail, s, code, walkCode_length, one_div] using hkraft

theorem cycleSum_le (d : ℕ) (hd : 1 ≤ d) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) (v : V) : cycleSum G d v ≤ (d + 1) / (2 * d) := by
  classical
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hd)
  have hnonneg : 0 ≤ (d : ℝ)⁻¹ := inv_nonneg.mpr (by positivity)
  have hsum : ∑ u ∈ univ.filter (G.Adj v), (d : ℝ)⁻¹ * greenTail G d 2 u v ≤ (d + 1) * (d : ℝ)⁻¹ := by
    calc
      _ ≤ ∑ u ∈ univ.filter (G.Adj v), (d : ℝ)⁻¹ := by
        apply Finset.sum_le_sum
        intro u hu
        have huv : G.Adj u v := (Finset.mem_filter.mp hu).2.symm
        have htail := greenTail_two_le_one d hd G hdeg u v huv
        simpa only [mul_one] using mul_le_mul_of_nonneg_left htail hnonneg
      _ = (univ.filter (G.Adj v)).card * (d : ℝ)⁻¹ := by simp [mul_comm]
      _ ≤ (d + 1) * (d : ℝ)⁻¹ := by
        gcongr
        have hfilter : univ.filter (G.Adj v) = G.neighborFinset v := by
          ext u
          simp [mem_neighborFinset]
        rw [hfilter, card_neighborFinset_eq_degree]
        exact_mod_cast hdeg v
  calc
    cycleSum G d v = (1 / 2 : ℝ) * ∑ u ∈ univ.filter (G.Adj v), (d : ℝ)⁻¹ * greenTail G d 2 u v := rfl
    _ ≤ (1 / 2 : ℝ) * ((d + 1) * (d : ℝ)⁻¹) := by
      exact mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = (d + 1) / (2 * d) := by field_simp

theorem cycleSum_le_three_quarters (d : ℕ) (hd : 2 ≤ d) (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1) (v : V) :
    cycleSum G d v ≤ 3 / 4 := by
  have hmain := cycleSum_le d (by omega) G hdeg v
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hfrac : (d + 1 : ℝ) / (2 * d) ≤ 3 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  exact hmain.trans hfrac

theorem exists_cycleSum_interval_value (d : ℕ) (hd : 1 ≤ d) (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1) (v : V) (n : ℕ) :
    ∃ D : ℝ, cycleSum G d v ≤ D ∧
      D ≤ min 1 (cycleSum G d v + 1 / (n + 1)) := by
  have hmain := cycleSum_le d hd G hdeg v
  have hfrac : (d + 1 : ℝ) / (2 * d) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hc : cycleSum G d v ≤ 1 := hmain.trans hfrac
  refine ⟨cycleSum G d v, le_rfl, le_min hc ?_⟩
  have hnonneg : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
  linarith

end CritFPTAS.P14

namespace CritFPTAS

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The main development's Green tail is the P14 one (identical bodies). -/
theorem greenTail_eq_P14 (G : SimpleGraph V) [DecidableRel G.Adj] (d l : ℕ) (x y : V) :
    Walks.greenTail G d l x y = P14.greenTail G d l x y := rfl

/-- The main development's cycle sum is the P14 one (identical bodies). -/
theorem cycleSum_eq_P14 (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (v : V) :
    cycleSum G d v = P14.cycleSum G d v := rfl

/-- **P14.** `cycleSum G d v ≤ (d+1)/(2d)` for maximum degree `≤ d+1`. -/
theorem cycleSum_le_half_succ (d : ℕ) (hd : 1 ≤ d) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) (v : V) : cycleSum G d v ≤ (d + 1) / (2 * d) := by
  rw [cycleSum_eq_P14]; exact P14.cycleSum_le d hd G hdeg v

/-- **P14, `d ≥ 2`.** `cycleSum G d v ≤ 3/4`. -/
theorem cycleSum_le_three_quarters (d : ℕ) (hd : 2 ≤ d) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) (v : V) : cycleSum G d v ≤ 3 / 4 := by
  rw [cycleSum_eq_P14]; exact P14.cycleSum_le_three_quarters d hd G hdeg v

namespace DirectedProblem

variable {d : ℕ}

/-- **The damping sandwich is satisfiable** (P14 consequence): for `d ≥ 2`, every directed problem
and every `n`, `D⁺ := cycleSum` satisfies `DampSandwich`. Hence the damping clause of `HYPM`
quantifies over a nonempty set of `D⁺`. -/
theorem dampSandwich_nonempty (hd : 2 ≤ d) (P : DirectedProblem V d) (n : ℕ) :
    ∃ Dp : V → ℝ, P.DampSandwich Dp n := by
  classical
  refine ⟨fun v => cycleSum P.GS d v, fun v => ⟨le_rfl, ?_⟩⟩
  have h34 := cycleSum_le_three_quarters d hd P.GS (fun w => P.GS_degree_le w) v
  have hpos : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  exact le_min (by linarith) (by linarith)

end DirectedProblem

end CritFPTAS
