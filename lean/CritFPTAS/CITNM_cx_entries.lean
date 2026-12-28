import CritFPTAS.CITNM_cx_params
import CritFPTAS.CITNM_centre_grid
import CritFPTAS.CITNM_engA_grid

/-! Cut entries at CITNMDefs.lean:351–382. The Gram value grid only needs the
bit length of MA2. Combine it with the centre mass grid before applying whitening. -/

set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false

namespace CritFPTAS.CITNM.cx

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM CriticalCounting.Walks.Cost
open CriticalCounting.Walks.Solve (readM)
open CritFPTAS.EngA CritFPTAS.KLA CritFPTAS.KEnum CritFPTAS.CITN

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

variable {S a b : ℕ}

theorem alphabet_pos {d : ℕ} (hd : 1 ≤ d) : 0 < CITN.nL d := by
  change 0 < (lettersQ d).length
  rw [KEnum.length_lettersQ]
  exact Nat.mul_pos (Nat.factorial_pos d) hd

theorem ma2_bits (a b : ℕ) : ∃ e : ℕ, ∀ {S m : ℕ} {q : Par},
    ParBd S q a → Bd S m b → Bd S (Nat.size (q.MA2 m)) e := by
  apply Exists.intro
  intro S m q hq hm
  have h2 := num hm.two 2
  have h := ((((hq.bs.qpow h2).qmul hq.hh).qmul hm.cast).qdiv hq.zg).qpow h2
  have hc := (h.plus 1).sub (size_ceil_le _)
  exact ((hc.add (num hm.two (Nat.size 1))).plus 1).sub (size_add_le _ _)

theorem gram_bits (d kθ a b : ℕ) : ∃ e : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (kp kc n h : ℕ) (η : ℚ) {S s m : ℕ} (c c' : HRec V d),
    let q := mkPar ⟨kθ,kp,kc⟩ n h η
    1 ≤ d → ParBd S q a → Bd S s 1 → Bd S m b →
    Bd S (sizeQ (gEnt P q.θ q.B q.J s (q.MA2 m) c c')) e := by
  obtain ⟨u, hu⟩ := ma2_bits a b
  apply Exists.intro
  intro V _ _ P kp kc n h η S s m c c' q hd hq hs hm
  let D := (kθ + 2) ^ (2 * q.J)
  have hD : 0 < D := by unfold D; positivity
  have hv := CS.cInst_valid hd P ⟨q.J, c.D, c'.D, [], none⟩ 0 s
      (ygFin q.θ q.B q.J c.u.toDart c'.u.toDart) D hD
      (CITN.N.cuts_nc_ygFin_grid ⟨kθ,kp,kc⟩ (Xb n h η) _ _)
  have hg : OnGrid (D * (CITN.nL d * q.MA2 m) ^ s * (D * D ^ s) * D) 1
      (engA (cInst P ⟨q.J,c.D,c'.D,[],none⟩ 0 s (ygFin q.θ q.B q.J c.u.toDart c'.u.toDart))
        (q.MA2 m) [cStart P q.J 0]) := CG.engA_grid _ _ D _ hv
  have hnL := alphabet_pos hd
  have hp : 0 < q.MA2 m := Nat.succ_pos _
  have hb := (num hs.two (kθ + 2)).bits.bpow (hq.j.times 2)
  have hl := (num hs.two (CITN.nL d)).bits.bmul (hu hq hm)
  have hgb := ((hb.bmul (hl.bpow hs)).bmul (hb.bmul (hb.bpow hs))).bmul hb
  exact (hq.bs.qpow (num hs.two 2)).qmul (hgb.grid (by positivity) hg)

structure CutBd (S : ℕ) (c : CutDM V d) (e : ℕ) : Prop where
  len : Bd S c.cs.length e
  dep : ∀ i, Bd S (c.cs.get i).D.length e
  w : ∀ k i, Bd S (sizeQ (c.W k i)) e

theorem cutS_bound (d kθ a : ℕ) : ∃ e : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (kp kc h : ℕ) (η : ℚ) {S s : ℕ},
    let q := mkPar ⟨kθ,kp,kc⟩ (Fintype.card V) h η
    1 ≤ d → ParBd S q a → Bd S s 1 → Bd S (Fintype.card V) 1 →
    CutBd S (NV.cutToM (cutS P q s)) e := by
  obtain ⟨g, hg⟩ := gram_bits d kθ a (1 + 1 + 1 + 1 + 1 + 1 + a)
  obtain ⟨w, hw⟩ := WT.whitenM_time_le
  apply Exists.intro
  intro V _ _ P kp kc h η S s q hd hq hs hv
  let cs := centres P q.θ q.B q.J q.MA1 q.Mc s
  have hp : 1 ≤ q.Mc := Nat.le_add_left 1 _
  have hl := ((card_bound hv).mul hq.mc).sub (CITN.N.citN_size_centres_le P q.θ q.B q.J q.MA1 q.Mc s hp)
  have hgrid := CG.centresM_grid P q.θ q.B q.J q.MA1 q.Mc s hp
  rw [NV.centresM_val] at hgrid
  have hnL := alphabet_pos hd
  have hm := ((num hs.two (CITN.nL d)).mul hq.mc).bits.bpow hs
  have hmass (i : Fin cs.length) := hm.grid (by positivity) (hgrid _ (cs.get_mem i)).1
  let G := gArr P q.θ q.B q.J s (q.MA2 cs.length) cs
  let M := arrMat cs.length (mkArr fun i k : Fin cs.length =>
    aget G i.val k.val + if i = k then q.δ ^ 2 / (cs.get i).m else 0)
  have hG (i k : Fin cs.length) : Bd S (sizeQ (aget G i.val k.val)) g := by
    unfold G
    rw [CITN.N.cuts_nc_aget_gArr]
    split <;> exact hg P kp kc _ h η _ _ hd hq hs hl
  have hdiag (i : Fin cs.length) := ((hq.dl.qpow (num hs.two 2)).qdiv (hmass i)).add (zeroQ hs.two)
  have combine {x y : ℚ} {b : ℕ} (hx : Bd S (sizeQ x) g) (hy : Bd S (sizeQ y + sizeQ 0) b)
      (p : Prop) [Decidable p] : Bd S (sizeQ (x + if p then y else 0)) (2 + (g + b + 1) + 1 + 1) := by
    split
    · exact hx.qadd hy.left
    · exact hx.qadd hy.right
  have hM (i k : Fin cs.length) := (combine (hG i k) (hdiag i) (i = k)).add hq.rh
  have uniform {e : ℕ} (hM : ∀ i k, Bd S (sizeQ (M i k) + sizeQ q.ρ) e)
      (hr : Bd S (sizeQ q.ρ) e) :
      ∀ i k : Fin cs.length, Bd S (sizeQ (aget (whitenArr cs.length M q.ρ) i.val k.val))
        ((1 + 1 + 1 + 1 + 1 + 1 + a + e + 1 + 2 + 1) * w) := by
    have hW := (hw cs.length (S ^ e) M q.ρ (fun i k => (hM i k).left.le) hr.le).2
    rw [NV.whitenM_val] at hW
    exact fun i k => (((hl.add (pwr hs.two e)).plus 2).pow w).sub (hW i k)
  have hW := uniform (by
    unfold M
    rw [CITN.N.cuts_sub_arrMat_mkArr]
    exact hM) (hq.rh.up (Nat.le_add_left _ _ |>.trans (Nat.le_add_right _ 1)))
  have unify {e : ℕ} (hw' : ∀ i k : Fin cs.length,
      Bd S (sizeQ (aget (whitenArr cs.length M q.ρ) i.val k.val)) e) :
      CutBd S (NV.cutToM (cutS P q s)) ((1 + 1 + 1 + 1 + 1 + 1 + a + 1 + 1) + e + 1) := by
    have cap := (hl.add hs).add (pwr hs.two e)
    refine ⟨cap.left.left, fun i => cap.left.right.sub (hgrid _ (cs.get_mem i)).2.2.2, ?_⟩
    exact fun k i => cap.right.sub (hw' k i).le
  exact unify hW

theorem cut_bound (d kθ a : ℕ) : ∃ e : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (kp kc h : ℕ) (η : ℚ) {S : ℕ} (j : ℕ),
    let q := mkPar ⟨kθ,kp,kc⟩ (Fintype.card V) h η
    1 ≤ d → ParBd S q a → Bd S h 1 → Bd S (Fintype.card V) 1 →
    CutBd S (cutAtM P (citCutsM P q h).val j).val e := by
  obtain ⟨e, he⟩ := cutS_bound d kθ a
  refine ⟨e + 2, ?_⟩
  intro V _ _ P kp kc h η S j q hd hq hh hv
  have hz : CutBd S (NV.cutToM (cut0 P)) (e + 2) := by
    rw [← NV.cut0M_eq]
    refine ⟨(num hh.two 1).up (by omega), ?_, fun _ _ => (oneQ hh.two).up (by omega)⟩
    intro i
    change Fin 1 at i
    fin_cases i
    exact (num hh.two 0).up (by omega)
  rw [NV.cutAtM_val]
  by_cases hj : j < h
  · rw [CITN.N.cuts_nc_cutAt P q hj]
    unfold cutD
    split
    · exact hz
    · have hs := he P kp kc h η hd hq (hh.sub hj.le) hv
      exact ⟨hs.len.up (by omega), fun i => (hs.dep i).up (by omega),
        fun i k => (hs.w i k).up (by omega)⟩
  · unfold cutAt citCuts
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
    simpa only [hj, dite_false, Option.getD_none] using hz

end CritFPTAS.CITNM.cx
