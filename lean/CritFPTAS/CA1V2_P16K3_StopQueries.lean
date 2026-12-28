import CritFPTAS.CA1V2_P16_alt_agy_U6Diff

/-! For a fixed stop gap, all words read by the change of the successor link
can be chosen before the numerical depth and spin samples are supplied.
They are prefixes of the slot chain, one-step branches, and block shells.
There are at most a constant times one plus the gap. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Stop
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi D4 P16 ConcreteD
open SC.Proj SCShort SCCutsPre SCLevels CompT11 Probe2Layout Probe2Layout.PTree
open altAgy altAgyR2
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096

def tips (n L : ℕ) : Finset (Pos n) :=
  insert [] ((univ.image fun j : Fin (n+1) => [j]) ∪ leaves (PTree.full L : PTree n))

def queries {n : ℕ} (J : ℕ → Fin (n+1)) (L g : ℕ) : Finset (Pos n) :=
  (range (g+1)).biUnion fun k =>
    (tips n L).image fun z => SC.Phi.K4.chainPath J k ++ z

section Positions
variable {n : ℕ} (J : ℕ → Fin (n+1)) (L g : ℕ)

lemma queries_card :
    (queries J L g).card ≤ (1 + g) * (tips n L).card := by
  unfold queries
  refine card_biUnion_le.trans ?_
  refine (sum_le_sum (g := fun _ => (tips n L).card) fun k _ => card_image_le).trans ?_
  simp only [sum_const, card_range, smul_eq_mul, Nat.add_comm g 1, le_refl]

lemma query_mem {k : ℕ} (hk : k ≤ g) {z : Pos n} (hz : z ∈ tips n L) :
    SC.Phi.K4.chainPath J k ++ z ∈ queries J L g :=
  mem_biUnion.mpr ⟨k,mem_range.mpr (Nat.lt_succ_of_le hk),mem_image.mpr ⟨z,hz,rfl⟩⟩

lemma query_chain {k : ℕ} (hk : k ≤ g) :
    SC.Phi.K4.chainPath J k ∈ queries J L g := by
  simpa only [List.append_nil] using query_mem J L g hk (mem_insert_self [] _)

lemma query_root : [] ∈ queries J L g := query_chain J L g (Nat.zero_le _)

lemma query_side {k : ℕ} (hk : k ≤ g) (j : Fin (n+1)) :
    SC.Phi.K4.chainPath J k ++ [j] ∈ queries J L g :=
  query_mem J L g hk (mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨j,mem_univ _,rfl⟩)))

lemma query_shell {k l : ℕ} (hk : k ≤ l) (hl : l ≤ g)
    {z : Pos n} (hz : z ∈ leaves (PTree.full L : PTree n)) :
    (SC.Phi.K4.chainPath J l).take k ++ z ∈ queries J L g := by
  rw [chainPath_take_eq hk]
  exact query_mem J L g (hk.trans hl) (mem_insert_of_mem (mem_union_right _ hz))

end Positions

section Slots
variable {n : ℕ} (x : Instc (n + 1)) (w : Word (n + 1) x.t) (i : D6.Index (n + 1) x.t)

lemma queries_stable {a : D6.Label (n + 1)} (ha : D6.physical x w i = some a)
    (L : ℕ) {g r : ℕ} (hgr : g ≤ r) :
    queries (D8.slot x w i r).J L g = queries (D8.slot x w i g).J L g := by
  induction r, hgr using Nat.le_induction with
  | base => rfl
  | succ r hr ih =>
    refine Eq.trans ?_ ih
    unfold queries
    refine biUnion_congr rfl fun k hk => ?_
    rw [slot_chainPath_agree x w i a ha ((Nat.le_of_lt_succ (mem_range.mp hk)).trans hr)]

def queryWords (T : Cut x.V (n+1)) (L g : ℕ) : Finset (Wd (n+1)) :=
  ((T.S.filter (fun wy => wy.length ≤ g)) ∩
    ((queries (D8.slot x w i g).J L g).image (fun y => (wordOf T [] y).getD [])))

theorem queryWords_card (T : Cut x.V (n+1)) (L g : ℕ) :
    (queryWords x w i T L g).card ≤ (1+g) * (tips n L).card :=
  (card_le_card inter_subset_right).trans (card_image_le.trans (queries_card _ _ _))

end Slots

section Sparse
variable {n m : ℕ} (hd : 2 ≤ n + 1) (Q : Quadrature (n + 1) m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc (n + 1))
local notation "L₀" => (plan hd Q ε h)
local notation "K₀" => (D6.Grid L₀ p x)

/-- Restricted form of `sum_tv_diff_le_dtSum`. A word is counted only once and only if
the slot's precomputed list of chain and shell queries contains it. -/
theorem sum_tv_diff_sparse (ht : 1 ≤ x.t) (w : Word (n + 1) x.t) (hw : (x.P.bareRun w).isSome)
    {η : D6.Sample L₀ p x} (hgood : SampleGood hd Q ε h p x η)
    (i : D6.Index (n + 1) x.t) (a : D6.Label (n + 1))
    (hphys : D6.physical x w i = some a) (hwgt : D6.weight x w i (some a) ≠ 1)
    {reach D r : ℕ} (hr : 1 ≤ r) (hDr : D + 1 ≤ r) (hreach : reach + 1 ≤ D)
    (hmn_r : D + 1 ≤ (D8.T0D (D8.slot x w i r)).mn)
    (hmn_r1 : D + 1 ≤ (D8.T0D (D8.slot x w i (r + 1))).mn)
    (L : ℕ) (U : Finset (Pos n))
    (hU : ∀ y ∈ U, y.length ≤ reach ∧ y ∈ queries (D8.slot x w i r).J L reach) :
    let draw := D6.observed x L₀ p η
    let D_r := D8.slot x w i r
    let D_r1 := D8.slot x w i (r + 1)
    let pmFn := D6.promote x w draw.status (some a)
    let pm : D8.Dart x → Bool := fun e => pmFn e.1 e.2
    let st_r := D8.marks x D_r (D8.terminals x K₀ D_r none) pm
    let st_r1 := D8.marks x D_r1 (D8.terminals x K₀ D_r1 none) pm
    let T := D6.cut x w i (some a)
    let rp := D6.actual x w L₀ draw.status
    ∑ y ∈ U, |tv (promAt (D8.T0D D_r) st_r) (D8.sigTD D_r draw.spin) y -
        tv (promAt (D8.T0D D_r1) st_r1) (D8.sigTD D_r1 draw.spin) y| ≤
      ∑ wy ∈ queryWords x w i T L reach,
        |∑ k : Fin 3, SCLevels.rowS x.P.GS (bbOf x.P w) { rp.F with y := fun _ => wy } r (i, k)
          (ConcreteD.bv draw.redraw)| := by
  classical
  dsimp only
  let draw := D6.observed x L₀ p η
  let D_r := D8.slot x w i r
  let D_r1 := D8.slot x w i (r + 1)
  let pmFn := D6.promote x w draw.status (some a)
  let pm : D8.Dart x → Bool := fun e => pmFn e.1 e.2
  let st_r := D8.marks x D_r (D8.terminals x K₀ D_r none) pm
  let st_r1 := D8.marks x D_r1 (D8.terminals x K₀ D_r1 none) pm
  let T := D6.cut x w i (some a)
  let rp := D6.actual x w L₀ draw.status
  let φ : Pos n → Wd (n + 1) := fun y => (wordOf T [] y).getD []
  have hspec : ∀ y ∈ U,
      φ y ∈ T.S.filter (fun wy => wy.length ≤ reach) ∧
      wordOf T [] y = some (φ y) ∧
      |tv (promAt (D8.T0D D_r) st_r) (D8.sigTD D_r draw.spin) y -
        tv (promAt (D8.T0D D_r1) st_r1) (D8.sigTD D_r1 draw.spin) y| =
      |∑ k : Fin 3, SCLevels.rowS x.P.GS (bbOf x.P w) { rp.F with y := fun _ => φ y } r (i, k)
        (ConcreteD.bv draw.redraw)| := by
    intro y hyU
    have hylen := (hU y hyU).1
    obtain ⟨wy, hwyS, hwyw, hwylen, hdiff⟩ := tv_diff_eq_rowS_sum hd Q ε h p x ht w hw hgood
      i a hphys hwgt hr hDr hmn_r hmn_r1 (by omega : y.length + 1 ≤ D)
    have hφ : φ y = wy := by
      change (wordOf (D6.cut x w i (some a)) [] y).getD [] = wy
      rw [hwyw]; rfl
    refine ⟨mem_filter.mpr ⟨hφ ▸ hwyS, by rw [hφ, hwylen]; exact hylen⟩, hφ ▸ hwyw, ?_⟩
    rw [hφ, hdiff]
  have hinj : Set.InjOn φ (U : Set (Pos n)) := fun y₁ hy₁ y₂ hy₂ heq =>
    wordOf_inj y₁ y₂ [] (φ y₁) (hspec y₁ hy₁).2.1 (heq ▸ (hspec y₂ hy₂).2.1)
  have hsub : U.image φ ⊆ queryWords x w i T L reach := fun wy hwy => by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hwy
    refine mem_inter.mpr ⟨(hspec y hy).1, mem_image.mpr ⟨y,?_,rfl⟩⟩
    rw [← queries_stable x w i hphys L (show reach ≤ r by omega)]
    exact (hU y hy).2
  let G : Wd (n + 1) → ℝ := fun wy =>
    |∑ k : Fin 3, SCLevels.rowS x.P.GS (bbOf x.P w) { rp.F with y := fun _ => wy } r (i, k)
      (ConcreteD.bv draw.redraw)|
  calc ∑ y ∈ U, |tv (promAt (D8.T0D D_r) st_r) (D8.sigTD D_r draw.spin) y -
          tv (promAt (D8.T0D D_r1) st_r1) (D8.sigTD D_r1 draw.spin) y|
      = ∑ y ∈ U, G (φ y) := sum_congr rfl fun y hy => (hspec y hy).2.2
    _ = ∑ wy ∈ U.image φ, G wy := (Finset.sum_image (f := G) fun _ hy₁ _ hy₂ he => hinj hy₁ hy₂ he).symm
    _ ≤ ∑ wy ∈ queryWords x w i T L reach, G wy :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _

end Sparse
end CritFPTAS.CA1V2J.P16.P16K3.Stop
end
