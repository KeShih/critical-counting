import CritFPTAS.ConcreteADefs

/-!
# ConcreteA PHI-INST, stage CA-0: shared helper lemmas and the identity lemmas (`ConcreteALib`, sorry-free)

Design log `reports/CONCRETEA-design.md` §4e (one library module for the line, written before parallel proving,
LOCAL_WORKFLOW §4e.4). Node proofs `ConcreteAN_<node>.lean` may import it.

**Identity lemmas** (the normal form changes nothing on raw data with the invariants; design log §2, D-CA1):
`RawConst.K2N_eq` (in `ConcreteADefs`), `initGn_eq_self`, `nfGn_orig_eq`, `nfGn_eq_self` (`GenNF`),
`univ2_nfGn_eq` (`UnivNF`), `nfVals2_eq_self` (`Vals2NF`), `nfVl_eq_self` (`Vals3NF`).
-/

namespace CritFPTAS.ConcreteA

open CritFPTAS.SC.Phi CritFPTAS.ReadoutAsm

/-- The clipped envelope lies in `[0, Wm]` for `Wm ≥ 0`. -/
theorem wenvN_mem {d m t : ℕ} {Tag Hd : Type} [MeasurableSpace Hd] {Wm : ℝ} (hW : 0 ≤ Wm)
    (B : Vals2.Vals d m t Hd Tag) (η : Hd) (sl : List (Option (Fin d))) (s m' : ℕ) :
    0 ≤ wenvN Wm B η sl s m' ∧ wenvN Wm B η sl s m' ≤ Wm := by
  unfold wenvN
  split_ifs
  · exact ⟨le_max_left _ _, max_le hW (min_le_left _ _)⟩
  · exact ⟨le_rfl, hW⟩

/-- The universe does not read `Hc` (definitional). -/
theorem univ2_withHc {d : ℕ} (K : PhiConst2) (H : ℕ) (Gn : UnivGen d) (t : ℕ) :
    univ2 (withHc K H) Gn t = univ2 K Gn t := rfl

/-- **Membership in the normalized universe**: a record of `univ2 K (nfGn K t Gn) t` passes the record filter of
`nfGn` and lies in the universe of `initGn K Gn`. -/
theorem mem_nfUniv {d : ℕ} {Gn : UnivGen d} {K : PhiConst2} {t : ℕ} {I : IRec2 d}
    (h : I ∈ univ2 K (nfGn K t Gn) t) :
    (LocRec K I ∧ ∀ J ∈ univ2 K (initGn K Gn) t, Compat K I J) ∧ I ∈ univ2 K (initGn K Gn) t := by
  classical
  have h' := h
  unfold univ2 at h
  rw [Finset.mem_filter, Finset.mem_biUnion] at h
  obtain ⟨⟨src, hsrc, hI⟩, hP, hW⟩ := h
  rw [Finset.mem_biUnion] at hI
  obtain ⟨f, hf, hIf⟩ := hI
  simp only [nfGn, Finset.mem_filter] at hIf
  refine ⟨hIf.2, ?_⟩
  unfold univ2
  rw [Finset.mem_filter, Finset.mem_biUnion]
  refine ⟨⟨src, hsrc, ?_⟩, hP, hW⟩
  rw [Finset.mem_biUnion]
  exact ⟨f, hf, hIf.1⟩

/-- `initGn` is the identity on generators with valid originals. -/
theorem initGn_eq_self {d : ℕ} {K : PhiConst2} {Gn : UnivGen d}
    (h : ∀ src ∈ Gn.orig, InitOK K.g K.c1WL src) : initGn K Gn = Gn := by
  classical
  cases Gn with
  | mk orig decor =>
    simp only [initGn, UnivGen.mk.injEq, and_true]
    exact Finset.filter_true_of_mem h

/-- `nfGn` keeps the originals when they are valid (K-ID's layer 1 reads `Gn.orig`, `KIDDefs.lean:542`). -/
theorem nfGn_orig_eq {d : ℕ} {K : PhiConst2} {t : ℕ} {Gn : UnivGen d}
    (h : ∀ src ∈ Gn.orig, InitOK K.g K.c1WL src) : (nfGn K t Gn).orig = Gn.orig := by
  show (initGn K Gn).orig = Gn.orig
  rw [initGn_eq_self h]

/-- **`nfGn` is the identity under `GenNF`.** -/
theorem nfGn_eq_self {d : ℕ} {K : PhiConst2} {t : ℕ} {Gn : UnivGen d} (h : GenNF K t Gn) :
    nfGn K t Gn = Gn := by
  classical
  obtain ⟨hinit, hdec⟩ := h
  have hi := initGn_eq_self hinit
  cases Gn with
  | mk orig decor =>
    simp only [nfGn, hi, UnivGen.mk.injEq, true_and]
    exact funext fun f => Finset.filter_true_of_mem fun I hI => hdec f I hI

/-- **`nfGn` keeps the universe under `UnivNF`** (the consumer clauses on the universe). -/
theorem univ2_nfGn_eq {d : ℕ} {K : PhiConst2} {t : ℕ} {Gn : UnivGen d} (h : UnivNF K t Gn) :
    univ2 K (nfGn K t Gn) t = univ2 K Gn t := by
  classical
  obtain ⟨hinit, huniv⟩ := h
  have hi := initGn_eq_self hinit
  apply Finset.Subset.antisymm
  · intro I hI
    have := (mem_nfUniv hI).2
    rwa [hi] at this
  · intro I hI
    have hI0 := hI
    have horig : (nfGn K t Gn).orig = Gn.orig := nfGn_orig_eq hinit
    unfold univ2 at hI ⊢
    rw [Finset.mem_filter, Finset.mem_biUnion] at hI ⊢
    obtain ⟨⟨src, hsrc, hIf⟩, hP, hW⟩ := hI
    rw [Finset.mem_biUnion] at hIf
    obtain ⟨f, hf, hIdec⟩ := hIf
    refine ⟨⟨src, horig ▸ hsrc, ?_⟩, ?_, hW⟩
    · rw [Finset.mem_biUnion]
      refine ⟨f, hf, ?_⟩
      simp only [nfGn, Finset.mem_filter]
      refine ⟨hIdec, (huniv I hI0).1, ?_⟩
      rw [hi]
      exact (huniv I hI0).2
    · obtain ⟨s, hs, f', hf', hff⟩ := hP
      exact ⟨s, horig ▸ hs, f', hf', hff⟩

/-- `pin` is the identity on factors constant in `v` on implicit records. -/
theorem pin_eq_self {d : ℕ} {I : IRec2 d} {f : ℂ → ℂ} (h : PinFix I f) : pin I f = f := by
  unfold pin
  split_ifs with hI
  · funext v
    exact (h hI v).symm
  · rfl

/-- **`nfVals2` is the identity under `Vals2NF`.** -/
theorem nfVals2_eq_self {d m t : ℕ} {Tag Hd : Type} [MeasurableSpace Hd] {C : RawConst} {M20 : ℕ}
    {B : Vals2.Vals d m t Hd Tag} (h : Vals2NF C M20 B) : nfVals2 C M20 B = B := by
  classical
  obtain ⟨hrow, huZ, hdem, hoth, hfilt, henv, hfore, hbsl, hlP, hcD, hcS⟩ := h
  have hW : wenvN C.WmaxN B = B.WenvP := by
    funext η sl s m'
    unfold wenvN
    rw [if_pos (henv sl s m').1, min_eq_right ((henv sl s m').2 η).2, max_eq_right ((henv sl s m').2 η).1]
  cases B with
  | mk Beta βLaw wordVal rowVal uZ rdEnc emEnc dem oth filt foreP WenvP BslP lP coefDP coefSP =>
    simp only [nfVals2, Vals2.Vals.mk.injEq, heq_eq_eq, true_and]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hW, ?_, ?_, ?_, ?_⟩
    · funext β p η I i
      unfold gateV
      rw [if_pos (hrow β p I i).1]
      exact pin_eq_self ((hrow β p I i).2 η)
    · funext p η a j
      rw [if_pos (huZ p a j)]
    · funext p η I τ
      rw [if_pos (hdem p I τ).1, min_eq_left ((hdem p I τ).2 η)]
    · funext p η I τ
      rw [if_pos (hoth p I τ).1, min_eq_left ((hoth p I τ).2 η)]
    · funext p η I J
      apply propext
      constructor
      · rintro (⟨rfl, himp⟩ | ⟨-, hf⟩)
        · exact (hfilt p I I).2 rfl himp η
        · exact hf
      · exact fun hf => Or.inr ⟨(hfilt p I J).1, hf⟩
    · funext η sl k
      rw [if_pos ⟨(hfore sl k).1, fun η' => by rw [hW]; exact (hfore sl k).2 η'⟩]
    · funext η sl x
      rw [if_pos (hbsl sl x)]
    · funext η sl x
      rw [if_pos (hlP sl x)]
    · funext η lp k
      rw [if_pos (hcD lp k)]
    · funext η sl lp k
      rw [if_pos (hcS sl lp k)]

/-- **`nfVl` is the identity under `Vals3NF`.** -/
theorem nfVl_eq_self {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type} {C : RawConst} {M20 : ℕ}
    {X : Hid3.HidIdx3 V d} {W : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V} (h : Vals3NF C M20 X W) :
    nfVl C M20 X W = W := by
  classical
  obtain ⟨hb, hc, hm, hs⟩ := h
  have hB := nfVals2_eq_self hb
  cases W with
  | mk base coefW multW runs spin =>
    cases base with
    | mk Beta βLaw wordVal rowVal uZ rdEnc emEnc dem oth filt foreP WenvP BslP lP coefDP coefSP =>
      simp only [nfVl] at hB ⊢
      simp only [Vals3.Vals.mk.injEq]
      refine ⟨hB, ?_, ?_, trivial, hs.symm⟩
      · apply heq_of_eq
        funext β p I
        unfold gateC
        rw [if_pos (hc β p I).1]
        exact pin_eq_self (hc β p I).2
      · apply heq_of_eq
        funext β p η I
        unfold gateV
        rw [if_pos (hm β p I).1]
        exact pin_eq_self ((hm β p I).2 η)

end CritFPTAS.ConcreteA
