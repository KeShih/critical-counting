import CriticalCounting.HardCore.Seeds.Forecast

/-! Rebase a directed call on G[S], on the vertex subtype itself. Neither deleted
vertices nor ports to them enter the new nominal law. Existing port labels and the
incoming dummy port are retained. This is a change of input to the estimator; no
equality of the two nominal laws, or change of measure between them, is asserted. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace CriticalCounting.Residual
open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {d : ℕ}

abbrev incl (S : Finset V) : ↥S ↪ V := Function.Embedding.subtype (fun v => v ∈ S)
abbrev graph (G : SimpleGraph V) (S : Finset V) : SimpleGraph ↥S :=
  G.induce (S : Set V)

/-- Outside neighbours become dummy ports; no surviving port is renumbered. -/
def trim (S : Finset V) : Option V → Option ↥S
  | none => none
  | some x => if h : x ∈ S then some ⟨x,h⟩ else none

lemma trim_some (S : Finset V) (o : Option V) (y : ↥S) :
    trim S o = some y ↔ o = some y.val := by
  cases o with
  | none => simp [trim]
  | some x =>
    by_cases hx : x ∈ S
    · simp [trim, hx, Subtype.ext_iff]
    · have hne : x ≠ y.val := fun he => hx (by rw [he]; exact y.property)
      simp [trim, hx, hne]

def ports (P : PortNumbering G d) (S : Finset V) : PortNumbering (graph G S) d where
  nbr x i := trim S (P.nbr x.val i)
  adj_iff x y := by
    change G.Adj x.val y.val ↔ ∃ i, trim S (P.nbr x.val i) = some y
    simp only [trim_some, P.adj_iff]

lemma ports_inj {P : PortNumbering G d} (hinj : P.PortInj) (S : Finset V) :
    (ports P S).PortInj := by
  intro x i j y hi hj
  exact hinj x.val i j y.val ((trim_some S _ y).mp hi) ((trim_some S _ y).mp hj)

/-- Retain the incoming port index. It is necessarily a dummy in the residual graph. -/
def root (s : HState V d) (hx : s.x ∈ s.S) : HState ↥s.S d :=
  ⟨univ, ⟨s.x, hx⟩, s.inc⟩

lemma root_good {P : PortNumbering G d} {s : HState V d} (hs : P.Good s) :
    (ports P s.S).Good (root s hs.1) := by
  refine ⟨mem_univ _, ?_⟩
  intro y hy
  have h : P.nbr s.x s.inc = some y.val := (trim_some s.S _ y).mp hy
  exact (hs.2 y.val h y.property).elim

lemma indep_map_iff (S : Finset V) (I : Finset ↥S) :
    IsIndep G (I.map (incl S)) ↔ IsIndep (graph G S) I := by
  constructor
  · intro h x hx y hy
    exact h _ (mem_map_of_mem (incl S) hx) _ (mem_map_of_mem (incl S) hy)
  · intro h x hx y hy
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
    exact h a ha b hb

/-- Reindex the independent sets exactly, with no isolated-vertex correction. -/
theorem hcZ_map (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (lam : ℝ) (R : Finset ↥S) :
    hcZ (graph G S) lam R = hcZ G lam (R.map (incl S)) := by
  unfold hcZ
  refine Finset.sum_bij (fun I _ => I.map (incl S)) ?_ ?_ ?_ ?_
  · intro I hI
    simpa only [mem_filter, mem_powerset, map_subset_map, indep_map_iff] using hI
  · intro I _ J _ h
    exact Finset.map_injective (incl S) h
  · intro J hJ
    have hsub := mem_powerset.mp (mem_filter.mp hJ).1
    have hJS : ∀ x ∈ J, x ∈ S := by
      intro x hx
      obtain ⟨y, _, rfl⟩ := mem_map.mp (hsub hx)
      exact y.property
    let I := J.subtype (fun x => x ∈ S)
    have e : I.map (incl S) = J := Finset.subtype_map_of_mem hJS
    refine ⟨I, ?_, e⟩
    have hm : I.map (incl S) ∈ (R.map (incl S)).powerset.filter (IsIndep G) := by
      rw [e]; exact hJ
    simpa only [mem_filter, mem_powerset, map_subset_map, indep_map_iff] using hm
  · intro I _
    rw [card_map]

lemma map_univ (S : Finset V) : (univ : Finset ↥S).map (incl S) = S := by
  have he : (univ : Finset ↥S) = S.attach := by ext; simp
  rw [he]
  exact Finset.attach_map_val

lemma map_delNbhd (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : ↥S) :
    (delNbhd (graph G S) univ x).map (incl S) = delNbhd G S x.val := by
  ext y
  constructor
  · intro h
    obtain ⟨z, hz, rfl⟩ := mem_map.mp h
    simp only [delNbhd, mem_sdiff, mem_insert, SimpleGraph.mem_neighborFinset, not_or] at hz ⊢
    exact ⟨z.property, fun e => hz.2.1 (Subtype.ext e), hz.2.2⟩
  · intro h
    simp only [delNbhd, mem_sdiff, mem_insert, SimpleGraph.mem_neighborFinset, not_or] at h
    refine mem_map.mpr ⟨⟨y,h.1⟩, ?_, rfl⟩
    simp only [delNbhd, mem_sdiff, mem_insert, SimpleGraph.mem_neighborFinset, not_or]
    exact ⟨mem_univ _, fun e => h.2.1 (congrArg Subtype.val e), h.2.2⟩

/-- The reindexed root has exactly the desired angle, for every activity. -/
theorem angle (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) (S : Finset V) (x : ↥S) :
    hcAngle (graph G S) lam univ x = hcAngle G lam S x.val := by
  simp only [hcAngle, mem_univ, x.property, if_true, hcOdds, hcZ_map, map_delNbhd,
    Finset.map_erase, map_univ]
  rfl

/-- A single exponent for every residual call, using K0 = 0 on the induced input. -/
theorem forecast (h : ForecastTheorem) (d : ℕ) (hd : 2 ≤ d)
    (U : Set (Fin d → ℂ)) (B : ℝ) (ho : IsOpen U)
    (hbox : ∀ y : Fin d → ℝ, (∀ i, y i ∈ Set.Icc (0 : ℝ) 2) → (fun i => (y i : ℂ)) ∈ U) :
    ∃ C : ℝ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (P : PortNumbering G d) (s : HState V d), P.PortInj → ∀ hs : P.Good s,
      ∀ L : ℝ, 2 + Real.log (2 * (Fintype.card V : ℝ) + 3) ≤ L →
        (ports P s.S).ForecastEstimate (root s hs.1) L ⌈L ^ C⌉₊ U B := by
  obtain ⟨C,hC⟩ := h d hd U B 0 ho hbox
  refine ⟨C, ?_⟩
  intro W _ _ H _ P s hi hs L hL
  refine hC ↥s.S (graph H s.S) (ports P s.S) (root s hs.1) (ports_inj hi _) (root_good hs)
    (by simp [root]) L ?_
  have hn : Fintype.card ↥s.S ≤ Fintype.card W := by
    rw [Fintype.card_coe]; exact card_le_univ _
  have hnr : (Fintype.card ↥s.S : ℝ) ≤ Fintype.card W := by exact_mod_cast hn
  refine le_trans ?_ hL
  exact add_le_add le_rfl (Real.log_le_log (by positivity) (by linarith))

/-- The estimator only has to accept a completely live initial vertex set. -/
abbrev Oracle (d : ℕ) :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
    PortNumbering H d → HState W d → ℝ

def estimate (P : PortNumbering G d) (A : Oracle d) (S : Finset V) (v : V) (i : Fin (d + 1)) :
    ℝ :=
  match P.rootChild S v i with
  | none => 0
  | some s => if hx : s.x ∈ s.S then A ↥s.S (graph G s.S) (ports P s.S) (root s hx) else 0

/-- The original deletion product, but each directed call now runs on its own vertex
subtype. The estimator may use different record types, horizons or test sets per call. -/
theorem algorithm_correct (hd : 2 ≤ d) (P : PortNumbering G d) (hi : P.PortInj)
    (l : List V) (hl : l.Nodup) (hcov : l.toFinset = univ) (A : Oracle d)
    {η : ℝ} (hη : 0 ≤ η)
    (ha : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
      (Q : PortNumbering H d) (s : HState W d), Fintype.card W ≤ Fintype.card V →
      Q.PortInj → Q.Good s → s.S = univ →
      |A W H Q s - hcAngle H (lamC d) s.S s.x| ≤ η) :
    |Real.log (hcEstimate (lamC d) (estimate P A) l univ) - Real.log (hcZ G (lamC d) univ)|
      ≤ 2 * Fintype.card V * (d + 1) * η := by
  have hlam := (lamC_pos hd).le
  rw [P.hcZ_eq_hcEstimate_true hlam l hl univ hcov]
  have hlen : l.length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hl, hcov, card_univ]
  rw [← hlen]
  apply abs_log_hcEstimate_sub_le hlam
  intro p _ i
  unfold estimate
  rcases hc : P.rootChild p.1 p.2 i with _ | s
  · simpa only [PortNumbering.stAngle, sub_zero, abs_zero] using hη
  · have hs := P.rootChild_good hc
    have hn : Fintype.card ↥s.S ≤ Fintype.card V := by
      rw [Fintype.card_coe]; exact card_le_univ _
    have hb := ha ↥s.S (graph G s.S) (ports P s.S) (root s hs.1) hn (ports_inj hi _)
      (root_good hs) rfl
    simp only [PortNumbering.stAngle, dif_pos hs.1]
    change |A ↥s.S (graph G s.S) (ports P s.S) (root s hs.1)
      - hcAngle (graph G s.S) (lamC d) univ (⟨s.x,hs.1⟩ : ↥s.S)| ≤ η at hb
    rw [angle] at hb
    exact hb

end CriticalCounting.Residual

