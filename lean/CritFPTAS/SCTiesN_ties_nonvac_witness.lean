import CritFPTAS.SCTiesDefs

/-!
# SC-TIES node proof: `ties_nonvac_witness` (`ties.md:7–58`, `GAPS` P16; adapted from `Probe2A2Instance`)
-/

noncomputable section

namespace CritFPTAS.SCTies.N

open Finset
open CritFPTAS.SCCube
open CritFPTAS.Probe2A2

private abbrev R3 := Fin 3 × Bool

private def exOut (r : R3) : Out R3 (Fin 3) (Fin 3) :=
  if r = (0, true) then .demand (.stretch 0) (0, false)
  else if r = (1, true) then .demand (.set 2) (2, true)
  else if r = (2, true) then .demand (.set 1) (1, true)
  else .none

private def exA : ArrowData R3 (Fin 3) (Fin 3) :=
  ⟨fun r => r.1, id, fun r => r.1, fun w => (w, false), exOut, fun _ => false⟩

private def exN : NameData R3 (Fin 3) where
  J := fun i => (i.1, !i.2)
  J_invol := by intro i; simp
  J_ne := by intro ⟨w, b⟩; cases b <;> simp
  isP := fun _ => False
  nWord := fun i => i.1
  nCopy := fun _ => false
  J_O := fun _ _ => ⟨rfl, rfl⟩
  J_P := fun _ h => h.elim

private def cid : R3 → Fin 4
  | (0, _) => 0
  | (1, true) => 1
  | (2, true) => 1
  | (1, false) => 2
  | (2, false) => 3

private lemma exA_conv : exA.Conv := by
  refine ⟨fun _ => rfl, fun _ _ h => h, ?_, ?_, ?_, fun _ => rfl, ?_⟩
  · unfold ArrowData.C2; decide
  · unfold ArrowData.Land; decide
  · unfold ArrowData.C3; decide
  · unfold ArrowData.C4; decide

private lemma exA_copy : exA.CopyEdge := fun _ _ _ => rfl

private lemma edge_01 : exA.edge (0, true) (0, false) := Or.inl ⟨.stretch 0, by decide⟩
private lemma edge_12 : exA.edge (1, true) (2, true) := Or.inl ⟨.set 2, by decide⟩
private lemma edge_21 : exA.edge (2, true) (1, true) := Or.inl ⟨.set 1, by decide⟩

private lemma cid_of_edge {x y : R3} (h : exA.edge x y) : cid x = cid y := by
  rw [edge_iff_succ] at h
  rcases x with ⟨i, b⟩
  fin_cases i <;> cases b <;> simp [arrowSucc, exA, exOut] at h <;> subst h <;> decide

private lemma cid_of_conn {x y : R3} (h : exA.Conn x y) : cid x = cid y := by
  induction h with
  | refl => rfl
  | fwd _ he ih => exact ih.trans (cid_of_edge he)
  | bwd _ he ih => exact ih.trans (cid_of_edge he).symm

private lemma conn_of_cid {x y : R3} (h : cid x = cid y) : exA.Conn x y := by
  rcases x with ⟨i, b⟩
  rcases y with ⟨j, b'⟩
  fin_cases i <;> cases b <;> fin_cases j <;> cases b' <;> simp [cid] at h
  · exact .refl _
  · exact .bwd (.refl _) edge_01
  · exact .fwd (.refl _) edge_01
  · exact .refl _
  · exact .refl _
  · exact .refl _
  · exact .fwd (.refl _) edge_12
  · exact .refl _
  · exact .fwd (.refl _) edge_21
  · exact .refl _

/-- Non-vacuity witness on `WeakComp A` (`ties.md:7–58`, `GAPS` P16). -/
theorem ties_nonvac_witness_proof : ShapeStmt → TiesNonVacStmt := by
  intro hShape
  classical
  have hsh : ShapeFacts exA := hShape exA
  let S : CompSys R3 R3 (Fin 3) (Fin 3) (WeakComp exA) :=
    compSysOf exA exN some (fun _ _ h => by cases h; rfl) (fun _ _ _ => rfl)
      (fun _ => 1 / 100) (fun _ => by norm_num) hsh
  let c0 : WeakComp exA := Quotient.mk (connSetoid exA) (0, false)
  let c1 : WeakComp exA := Quotient.mk (connSetoid exA) (1, true)
  let c2 : WeakComp exA := Quotient.mk (connSetoid exA) (1, false)
  let c3 : WeakComp exA := Quotient.mk (connSetoid exA) (2, false)
  have hmk_eq : ∀ x y : R3, Quotient.mk (connSetoid exA) x = Quotient.mk (connSetoid exA) y ↔
      cid x = cid y := fun x y =>
    ⟨fun h => cid_of_conn (Quotient.exact h), fun h => Quotient.sound (conn_of_cid h)⟩
  have hcomp_cases : ∀ c : WeakComp exA, c = c0 ∨ c = c1 ∨ c = c2 ∨ c = c3 := by
    intro c
    obtain ⟨⟨i, b⟩, rfl⟩ := Quotient.exists_rep c
    fin_cases i <;> cases b
    · exact Or.inl ((hmk_eq _ _).mpr rfl)
    · exact Or.inl ((hmk_eq _ _).mpr rfl)
    · exact Or.inr (Or.inr (Or.inl ((hmk_eq _ _).mpr rfl)))
    · exact Or.inr (Or.inl ((hmk_eq _ _).mpr rfl))
    · exact Or.inr (Or.inr (Or.inr ((hmk_eq _ _).mpr rfl)))
    · exact Or.inr (Or.inl ((hmk_eq _ _).mpr rfl))
  have hrows0 : compRows exA c0 = {(0, false), (0, true)} := by
    ext r; rw [mem_compRows, hmk_eq]; fin_cases r <;> decide
  have hrows1 : compRows exA c1 = {(1, true), (2, true)} := by
    ext r; rw [mem_compRows, hmk_eq]; fin_cases r <;> decide
  have hrows2 : compRows exA c2 = {(1, false)} := by
    ext r; rw [mem_compRows, hmk_eq]; fin_cases r <;> decide
  have hrows3 : compRows exA c3 = {(2, false)} := by
    ext r; rw [mem_compRows, hmk_eq]; fin_cases r <;> decide
  have hnames_eq : ∀ c, S.names c = compRows exA c := by
    intro c; ext r; rw [S.mem_names]
    constructor
    · rintro ⟨r', hr', h⟩; cases h; exact hr'
    · intro hr; exact ⟨r, hr, rfl⟩
  have hsinks0 : compSinks exA c0 = {(0, false)} := by
    ext r; simp only [compSinks, mem_filter, hrows0, mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hs⟩
      · rfl
      · simp [arrowSucc, exA, exOut] at hs
    · rintro rfl; exact ⟨Or.inl rfl, by decide⟩
  have hsinks1 : compSinks exA c1 = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro r hr; simp only [compSinks, mem_filter, hrows1, mem_insert, mem_singleton] at hr
    rcases hr.1 with rfl | rfl <;> simp [arrowSucc, exA, exOut] at hr
  have hsinks2 : compSinks exA c2 = {(1, false)} := by
    ext r; simp only [compSinks, mem_filter, hrows2, mem_singleton]
    constructor
    · rintro ⟨rfl, _⟩; rfl
    · rintro rfl; exact ⟨rfl, by decide⟩
  have hsinks3 : compSinks exA c3 = {(2, false)} := by
    ext r; simp only [compSinks, mem_filter, hrows3, mem_singleton]
    constructor
    · rintro ⟨rfl, _⟩; rfl
    · rintro rfl; exact ⟨rfl, by decide⟩
  have hper1 : compPer exA c1 = {(1, true), (2, true)} := by
    ext r; simp only [compPer, mem_filter, hrows1, mem_insert, mem_singleton]
    constructor
    · exact And.left
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, Relation.TransGen.tail (Relation.TransGen.single edge_12) edge_21⟩
      · exact ⟨Or.inr rfl, Relation.TransGen.tail (Relation.TransGen.single edge_21) edge_12⟩
  have hsh0 : S.shape c0 = .forecast (0, false) true := by
    show compShape exA c0 = _
    unfold compShape; dsimp only
    have hne : (compSinks exA c0).Nonempty := by rw [hsinks0]; exact singleton_nonempty _
    rw [dif_pos hne]
    have hch : hne.choose = (0, false) :=
      mem_singleton.mp (hsinks0 ▸ hne.choose_spec)
    rw [hch]
    have hout : exA.out (0, false) = .none := by decide
    have hhit : ∃ u : R3, exA.edge u (0, false) := ⟨(0, true), edge_01⟩
    simp [hout, hhit]
  have hsh1_two : ∃ v₁ v₂, S.shape c1 = .two v₁ v₂ ∧ ({v₁, v₂} : Finset R3) = {(1, true), (2, true)} := by
    show ∃ v₁ v₂, compShape exA c1 = .two v₁ v₂ ∧ _
    unfold compShape; dsimp only
    have hne : ¬ (compSinks exA c1).Nonempty := by rw [hsinks1]; simp
    have hcard : (compPer exA c1).card = 2 := by rw [hper1]; decide
    rw [dif_neg hne, dif_neg (by omega), dif_pos hcard]
    have hspec := (Finset.card_eq_two.mp hcard).choose_spec.choose_spec
    exact ⟨_, _, rfl, by rw [← hspec.2, hper1]⟩
  have hsh2 : S.shape c2 = .forecast (1, false) false := by
    show compShape exA c2 = _
    unfold compShape; dsimp only
    have hne : (compSinks exA c2).Nonempty := by rw [hsinks2]; exact singleton_nonempty _
    rw [dif_pos hne]
    have hch : hne.choose = (1, false) :=
      mem_singleton.mp (hsinks2 ▸ hne.choose_spec)
    rw [hch]
    have hout : exA.out (1, false) = .none := by decide
    have hno : ¬ ∃ u : R3, exA.edge u (1, false) := by
      rintro ⟨u, hu⟩
      rw [edge_iff_succ] at hu
      fin_cases u <;> simp [arrowSucc, exA, exOut] at hu
    simp [hout, hno]
  have hsh3 : S.shape c3 = .forecast (2, false) false := by
    show compShape exA c3 = _
    unfold compShape; dsimp only
    have hne : (compSinks exA c3).Nonempty := by rw [hsinks3]; exact singleton_nonempty _
    rw [dif_pos hne]
    have hch : hne.choose = (2, false) :=
      mem_singleton.mp (hsinks3 ▸ hne.choose_spec)
    rw [hch]
    have hout : exA.out (2, false) = .none := by decide
    have hno : ¬ ∃ u : R3, exA.edge u (2, false) := by
      rintro ⟨u, hu⟩
      rw [edge_iff_succ] at hu
      fin_cases u <;> simp [arrowSucc, exA, exOut] at hu
    simp [hout, hno]
  have hct0 : S.ctype c0 = .rootHit := by
    unfold CompSys.ctype; rw [hsh0]
  have hct1 : S.ctype c1 = .shortTwo := by
    obtain ⟨v₁, v₂, hsh1, hpair⟩ := hsh1_two
    have hnot_off : ¬ S.offOrd c1 := by
      rintro ⟨r, hr, -, hnot⟩
      have hcyc : (S.shape c1).cycRows = {(1, true), (2, true)} := by
        rw [hsh1, Shape.cycRows, hpair]
      rw [hcyc] at hnot
      exact hnot (hrows1 ▸ hr)
    have hcard_n : (S.names c1).card = 2 := by rw [hnames_eq, hrows1]; decide
    unfold CompSys.ctype
    rw [hsh1]
    simp [hnot_off, hcard_n]
  have hct2 : S.ctype c2 = .unhitOrd := by
    unfold CompSys.ctype; rw [hsh2]; rfl
  have hct3 : S.ctype c3 = .unhitOrd := by
    unfold CompSys.ctype; rw [hsh3]; rfl
  refine ⟨exA, exN, hsh, S, exA_conv, exA_copy, ?_, ?_, ?_, ?_⟩
  · intro c
    rcases hcomp_cases c with rfl | rfl | rfl | rfl
    · rw [hct0]; decide
    · rw [hct1]; decide
    · rw [hct2]; decide
    · rw [hct3]; decide
  · exact S.tieData_KJ exA_conv exA_copy
  · unfold TieData.Kmat
    have hf : univ.filter (fun c => S.tieData.cls c = .two ∧ ((1, true) : R3) ∈ S.tieData.names c ∧
        ((2, true) : R3) ∈ S.tieData.names c ∧ ((1, true) : R3) ≠ (2, true)) = {c1} := by
      ext c
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      change (classOf (S.ctype c) = .two ∧ (1, true) ∈ S.names c ∧ (2, true) ∈ S.names c ∧
        ((1, true) : R3) ≠ (2, true)) ↔ c = c1
      constructor
      · intro h
        rcases hcomp_cases c with rfl | rfl | rfl | rfl
        · rw [hct0] at h; simp [classOf] at h
        · rfl
        · rw [hct2] at h; simp [classOf] at h
        · rw [hct3] at h; simp [classOf] at h
      · rintro rfl
        rw [hct1, hnames_eq, hrows1]
        exact ⟨rfl, by simp, by simp, by decide⟩
    rw [hf, sum_singleton]
    rfl
  · refine ⟨c0, hct0, ?_, ?_⟩
    · rw [hnames_eq, hrows0]; exact ⟨(0, false), by simp⟩
    · intro i hi
      rw [hnames_eq, hrows0] at hi ⊢
      simp only [mem_insert, mem_singleton] at hi ⊢
      rcases hi with rfl | rfl <;> simp [S, compSysOf, exN]

end CritFPTAS.SCTies.N
