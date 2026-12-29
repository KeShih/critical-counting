import FPTASBoth.Comp.SelCore
import FPTASBoth.LA.LDLSize
import CritFPTAS.CompCN_cutsQ_ok
import CriticalCounting.Walks.Cost.HCLevelBase

/-! A uniform bound on the complete SEL-HS prefix state. As in
MSARunN_compressQSM_time, the Schur levels cover every possible future
sequence of grid vectors. Here their entry bound uses the bit length of N.
It does not require a unary encoding or an upper bound on N itself. -/

open Turing.MultiTapeTM
open CritFPTAS CritFPTAS.CompC CritFPTAS.CompC.N
open CriticalCounting.Ising.Cost
open CriticalCounting.Walks.Cost
open CriticalCounting.Walks.Solve (schur)
open Matrix

namespace FPTASBoth.HardInput.Store.CompAlg.Sel

variable {r n L f σ N : ℕ}

private def gram (Q : Matrix (Fin r) (Fin r) ℚ) (x : Fin n → Fin r → ℚ) :
    Matrix (Fin n) (Fin n) ℚ := fun i j => x i ⬝ᵥ Q *ᵥ x j

private def Levels (L f σ : ℕ) (Q : Matrix (Fin r) (Fin r) ℚ) : Prop :=
  ∀ n, n ≤ f + 2 → ∀ x : Fin n → Fin r → ℚ, (∀ i j, sizeQ (x i j) ≤ 2 * L + 2) →
    KLA.LDLLev σ n (gram Q x)

def entryCap (D r L f : ℕ) : ℕ :=
  (f + 2 + sumSz r (2 * L + 2 + (2 * L + 2)) + 2) ^ D

private theorem startLevels : ∃ D : ℕ, ∀ r L f k : ℕ, k ≤ f →
    Levels L k (entryCap D r L f) (1 : Matrix (Fin r) (Fin r) ℚ) := by
  obtain ⟨D, hD⟩ := KLA.N.ldlLev_bits
  refine ⟨D, fun r L f k hk n hn x hx => KLA.LDLLev.mono
    (Nat.pow_le_pow_left (Nat.add_le_add_right
      (Nat.add_le_add_right (show n ≤ f + 2 by omega)
        (sumSz r (2 * L + 2 + (2 * L + 2)))) 2) D) (hD n _ _ ?_)⟩
  intro i j
  simp only [gram, one_mulVec, dotProduct]
  rw [← Fin.sum_ofFn]
  refine sizeQ_list_sum_le _ (fun q hq => ?_) (by simp)
  obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hq
  exact (sizeQ_mul_le _ _).trans (Nat.add_le_add (hx i a) (hx j a))

private theorem Levels.bits {Q : Matrix (Fin r) (Fin r) ℚ} (h : Levels L f σ Q)
    (i : Fin r) (x : Fin r → ℚ) (hx : ∀ j, sizeQ (x j) ≤ 2 * L + 2) :
    sizeQ ((Q *ᵥ x) i) ≤ σ := by
  let y : Fin 2 → Fin r → ℚ := ![Pi.single i 1, x]
  have hy : ∀ k j, sizeQ (y k j) ≤ 2 * L + 2 := by
    intro k j
    fin_cases k
    · change sizeQ ((Pi.single i 1 : Fin r → ℚ) j) ≤ _
      rw [Pi.single_apply]
      split <;> simp
    · exact hx j
  have hl := h 2 (by omega) y hy
  rw [KLA.LDLLev] at hl
  have ht := hl.1 0 1
  change sizeQ (Pi.single i 1 ⬝ᵥ Q *ᵥ x) ≤ σ at ht
  rwa [single_one_dotProduct] at ht

private theorem Levels.entry {Q : Matrix (Fin r) (Fin r) ℚ} (h : Levels L f σ Q)
    (i j : Fin r) : sizeQ (Q i j) ≤ σ := by
  have ht := h.bits i (Pi.single j 1) (by
    intro k
    rw [Pi.single_apply]
    split <;> simp)
  rw [mulVec_single_one] at ht
  exact ht

private theorem Levels.step {Q : Matrix (Fin r) (Fin r) ℚ} (h : Levels L (f+1) σ Q)
    (hs : Qᵀ = Q) (hi : Q * Q = Q)
    (g : Fin r → ℚ) (hg : ∀ i, sizeQ (g i) ≤ 2 * L + 2)
    (hb : 0 < (Q *ᵥ g) ⬝ᵥ (Q *ᵥ g)) :
    Levels L f σ (KLA.projRankOne Q (Q *ᵥ g)) := by
  intro n hn x hx
  have hl := h (n+1) (by omega) (Fin.cons g x) (by
    intro i j
    cases i using Fin.cases
    · exact hg j
    · exact hx _ j)
  rw [KLA.LDLLev] at hl
  have hgQ (v : Fin r → ℚ) : g ⬝ᵥ Q *ᵥ v = (Q *ᵥ g) ⬝ᵥ v := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hs]
  have hβ : g ⬝ᵥ Q *ᵥ g = (Q *ᵥ g) ⬝ᵥ (Q *ᵥ g) := by
    rw [← hgQ (Q *ᵥ g), mulVec_mulVec, hi]
  have hq : KLA.projRankOne Q (Q *ᵥ g) = Q - rk1 (Q *ᵥ g) := by
    ext i j
    simp only [KLA.projRankOne, rk1, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul,
      dotProduct, div_eq_inv_mul]
  rw [hq, show gram (Q - rk1 (Q *ᵥ g)) x = schur (gram Q (Fin.cons g x)) from by
    ext i j
    simp only [gram, schur, Fin.cons_succ, Fin.cons_zero, sub_mulVec, rk1_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, hβ, hgQ]
    ring]
  exact hl.2.2 (show 0 < g ⬝ᵥ Q *ᵥ g by rw [hβ]; exact hb)

private theorem gridBits (N : ℕ) (c : Fin r → ℚ) (i : Fin r) :
    sizeQ (gridRound N ((supNorm c)⁻¹ • c) i) ≤ 2 * Nat.size N + 2 := by
  rcases Nat.eq_zero_or_pos N with hz | hp
  · simp [hz,gridRound]
  have h : OnGrid N 1 (gridRound N ((supNorm c)⁻¹ • c) i) := by
    refine ⟨⌊(N : ℚ) * (((supNorm c)⁻¹ • c) i)⌋, ?_, ?_⟩
    · unfold gridRound
      exact div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hp.ne')
    · simpa only [Nat.cast_one] using abs_gridRound_le N c i
  refine (h.sizeQ_le hp).trans ?_
  simp only [gsz,one_mul]
  omega

private theorem goodStep {Q C : Matrix (Fin r) (Fin r) ℚ} {θ : ℚ} {b : Fin r → ℚ}
    (h : selStep C θ N Q = some b) :
    ∃ g : Fin r → ℚ, (∀ i, sizeQ (g i) ≤ 2 * Nat.size N + 2) ∧ b = Q *ᵥ g ∧
      0 < b ⬝ᵥ b := by
  simp only [selStep,matA_eq] at h
  split at h
  · cases h
  split at h
  · cases h
  next k _ =>
    simp only [vecA_eq] at h
    split at h
    · cases h
    next hn =>
      cases h
      exact ⟨_, gridBits N (colOf (Q * C * Q) k), rfl,
        lt_of_le_of_ne (CompC.N.dot_self_nonneg _) (Ne.symm hn)⟩

private theorem selBits (C : Matrix (Fin r) (Fin r) ℚ) (θ : ℚ)
    (N k : ℕ) (Q : Matrix (Fin r) (Fin r) ℚ) (bs : List (Fin r → ℚ))
    (hs : Qᵀ = Q) (hi : Q * Q = Q) (hl : Levels (Nat.size N) k σ Q)
    (hbs : ∀ b ∈ bs, ∀ i, sizeQ (b i) ≤ σ) :
    let u := selHS C θ N k Q bs
    (∀ i j, sizeQ (u.1 i j) ≤ σ) ∧
    (∀ b ∈ u.2, ∀ i, sizeQ (b i) ≤ σ) ∧ u.2.length ≤ bs.length + k := by
  dsimp only
  induction k generalizing Q bs with
  | zero => exact ⟨hl.entry,hbs,le_rfl⟩
  | succ k ih =>
    rw [selHS]
    cases hb : selStep C θ N Q with
    | none => exact ⟨hl.entry,hbs,Nat.le_add_right _ _⟩
    | some b =>
      obtain ⟨g,hg,rfl,hpos⟩ := goodStep hb
      have hn : Q *ᵥ g ≠ 0 := by
        intro he
        rw [he,zero_dotProduct] at hpos
        exact lt_irrefl _ hpos
      have hsp := KLA.projRankOne_spec Q (Q *ᵥ g) hs hi (by rw [mulVec_mulVec,hi]) hn
      have hrec := ih _ (bs ++ [Q *ᵥ g]) hsp.1 hsp.2.1 (hl.step hs hi g hg hpos)
        (by
          intro b hmem
          simp only [List.mem_append,List.mem_singleton] at hmem
          rcases hmem with he|rfl
          · exact hbs b he
          · exact fun i => hl.bits i g hg)
      simp only [matA_eq]
      refine ⟨hrec.1,hrec.2.1,?_⟩
      have ht := hrec.2.2
      rw [List.length_append,List.length_singleton] at ht
      omega

def cap (D r L f : ℕ) : ℕ :=
  let σ := entryCap D r L f
  2 * LA.LDL.mCap r σ + 1 + f * (2 * LA.LDL.vCap r σ + 1)

/-- The bound is uniform over all rational input entries and thresholds. -/
theorem typed_bound : ∃ D : ℕ, ∀ {r : ℕ} (C : LA.LDL.Square r) (θ : ℚ) (N f k : ℕ),
    k ≤ f → (encCut (reprPair (selHS C θ N k 1 []))).length ≤ cap D r (Nat.size N) f := by
  obtain ⟨D,hD⟩ := startLevels
  refine ⟨D,?_⟩
  intro r C θ N f k hk
  let u := selHS C θ N k 1 []
  let σ := entryCap D r (Nat.size N) f
  obtain ⟨hq,hb,hlen⟩ := selBits C θ N k 1 [] (by simp) (by simp)
    (hD r (Nat.size N) f k hk) (by simp)
  have hm : (LA.encMat (LA.mat u.1)).length ≤ LA.LDL.mCap r σ :=
    LA.LDL.length_mat_le (S := u.1) le_rfl hq
  have hlist : (encList LA.encVec (u.2.map LA.vec)).length ≤
      f * (2 * LA.LDL.vCap r σ + 1) := by
    refine BitLength.framed LA.encVec ?_ ?_
    · rw [List.length_map]
      exact hlen.trans (by simpa using hk)
    · intro b he
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
      exact LA.LDL.length_vec_le (x := v) le_rfl (hb v hv)
  simp only [encCut,reprPair,length_encProd,cap]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hm) 1) hlist

theorem cap_poly {X : Type} {s r L f : X → ℕ} (D : ℕ)
    (hr : PolyBounded s r) (hL : PolyBounded s L) (hf : PolyBounded s f) :
    PolyBounded s (fun x => cap D (r x) (L x) (f x)) := by
  have hq := ((PolyBounded.const 2).mul hL).add (.const 2)
  have hp := hq.add hq
  have hs := ((((PolyBounded.const 2).mul (hr.mul hp)).add hp).add
    (hr.mono (u := fun x => Nat.size (r x)) (fun x => size_le_self (r x)))).add (.const 4)
  have ha := ((((hf.add (.const 2)).add hs).add (.const 2)).pow D)
  have hv := hr.mul (((PolyBounded.const 4).mul ha).add (.const 5))
  have hw := ((PolyBounded.const 2).mul hv).add (.const 1)
  exact (((PolyBounded.const 2).mul (hr.mul hw)).add (.const 1)).add (hf.mul hw)

/-- Padding is performed before the first iteration, so even malformed
matrices satisfy exactly the same invariant as ordinary square matrices. -/
theorem raw_bound : ∃ D : ℕ, ∀ (C : LA.Mat) (θ : ℚ) (N f k : ℕ), k ≤ f →
    (encCut (select C θ N k)).length ≤ cap D C.length (Nat.size N) f := by
  obtain ⟨D,hD⟩ := typed_bound
  refine ⟨D, fun C θ N f k hk => ?_⟩
  rw [select,LA.LDL.square_mat,start,LA.ident_eq]
  change (encCut ((step (LA.mat (LA.LDL.unpack C),θ,N))^[k]
    (LA.mat (1 : LA.LDL.Square C.length), ([] : List (Fin C.length → ℚ)).map LA.vec))).length ≤ _
  rw [iterate_eq]
  exact hD (LA.LDL.unpack C) θ N f k hk

/-- Capacity for the *entire* outer state after j cuts. This bound
is independent of both the preceding projectors and the covariance data. -/
def cutsCap (D kc X r j : ℕ) : ℕ :=
  j * (2 * cap D r (Nat.size (nSel kc X r)) (fuel kc X) + 1)

theorem cutsCap_poly {E : Type} {s X r j : E → ℕ} (D kc : ℕ)
    (hX : PolyBounded s X) (hr : PolyBounded s r) (hj : PolyBounded s j) :
    PolyBounded s (fun x => cutsCap D kc (X x) (r x) (j x)) := by
  have hp := hX.pow (24 * kc + 16)
  have hf := ((PolyBounded.const 288).mul hp).add (.const 1)
  have hn : PolyBounded s (fun x => nSel kc (X x) (r x)) :=
    ((PolyBounded.const 8).mul (hr.add (.const 1))).mul
      ((PolyBounded.const 8).add ((PolyBounded.const 1152).mul hp))
  have hL : PolyBounded s (fun x => Nat.size (nSel kc (X x) (r x))) :=
    hn.mono (fun x => size_le_self _)
  exact hj.mul (((PolyBounded.const 2).mul (cap_poly D hr hL hf)).add (.const 1))

open CritFPTAS.KEnum in
theorem cutsQ_bound : ∃ D : ℕ, ∀ {d : ℕ} (cit : CITN.CITProc d) (kc : ℕ)
    {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (T : PublicTable V d) (sE : SuppEnum T) (X : ℕ) (f : RProd V d) (j : ℕ),
    (encList encCut ((cutsQ cit kc P T sE X f j).map cut)).length ≤ cutsCap D kc X f.r j := by
  obtain ⟨D,hD⟩ := raw_bound
  refine ⟨D,?_⟩
  intro d cit kc V inst1 inst2 P T sE X f j
  let B := cap D f.r (Nat.size (nSel kc X f.r)) (fuel kc X)
  have hstep (cs : List (CutQ f.r)) (s : ℕ) :
      (encCut (cut (cutStep cit kc P T sE X f cs s))).length ≤ B := by
    rw [← cutStep_eq]
    have h := hD (LA.mat (shiftQ (nCov kc X f.r) (eta1 kc X f.r)
      (covQ cit P T sE f cs s (etaC kc X f.r)))) (theta kc X)
      (nSel kc X f.r) (fuel kc X) (fuel kc X) le_rfl
    rwa [LA.length_mat] at h
  have hprefix : (cutsQ cit kc P T sE X f j).length = j ∧
      ∀ c ∈ cutsQ cit kc P T sE X f j, (encCut (cut c)).length ≤ B := by
    induction j with
    | zero => simp [cutsQ]
    | succ j ih =>
      rw [cutsQ]
      constructor
      · simp [ih.1]
      · intro c hc
        simp only [List.mem_append,List.mem_singleton] at hc
        rcases hc with he | rfl
        · exact ih.2 c he
        · exact hstep _ _
  refine BitLength.framed encCut (n := j) (b := B) ?_ ?_
  · rw [List.length_map,hprefix.1] <;> exact le_rfl
  · intro c hc
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hc
    exact hprefix.2 v hv

#print axioms cutsQ_bound
#print axioms cutsCap_poly
#print axioms typed_bound
#print axioms cap_poly
#print axioms raw_bound

end FPTASBoth.HardInput.Store.CompAlg.Sel
