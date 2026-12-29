import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_D13
import CritFPTAS.CA1V2_P4
import CritFPTAS.CA1V2_P25_Frame
import CritFPTAS.CA1V2_P25_R12
import CritFPTAS.CA1V2_P25_Sources
import CritFPTAS.CA1V2_P24
import CritFPTAS.CA1V2_P17
import CritFPTAS.CA1V2_P20
import CritFPTAS.CA1V2_P5
import CritFPTAS.AHCounter
import CritFPTAS.CA1V2_P25_Tables

/-!
# CA-1 v2, P25. Norm of the local request machine

CA1V2JSelected.lean:170, CA1V2-design.md:93–97 and packets.md:27–46.

The endpoint estimates, misses, auxiliary menus, correction multiplicity
and the zero-cost specialization are unconditional. `normQ_of_positive`
reduces the general field to `PositiveVariation` on nonempty placements.
`incidence_price` pays for the arrow choices in `normQ_of_frames`.
`normQ_of_budget` charges all D4 menus and stop decisions. It requires
counting distinct final work lists per source, bounding the local tables
and estimating rows via `Masks.changePrice_of_inspects`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J
open AH ReadoutAsm CA2 Finset
open D10 (Code Trial)
open SC.Phi (ReqKind trialKind)
namespace P25
attribute [local irreducible] D0.variation D0.tube D0.attenuation
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
variable {d m : ℕ} (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)

/-! ## The terminal functional, including every private grade -/

private theorem budget_one (N : ℕ) (α : ℝ) : 1 ≤ D12.budget N α :=
  one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (Nat.cast_nonneg N))
    (one_le_pow₀ (le_max_left _ _))

private theorem restore_le {B : Type} [Fintype B] [DecidableEq B] (N : ℕ) (α : ℝ) (e : B) :
    ‖D12.restore N α e‖ ≤ D12.budget N α := by
  unfold D12.restore
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin (N+1), max 1 |α⁻¹| ^ N := by
      refine sum_le_sum fun g _ => ?_
      rw [norm_smul, PiLp.norm_single, norm_one, mul_one, norm_pow, norm_inv,
        Complex.norm_real, Real.norm_eq_abs, abs_inv]
      exact (pow_le_pow_left₀ (by positivity) (le_max_right 1 |α|⁻¹) g.val).trans
        (pow_le_pow_right₀ (le_max_left _ _) (Nat.le_of_lt_succ g.isLt))
    _ = _ := by simp [D12.budget]

theorem scale_one : 1 ≤ D12.S₀ L p x := budget_one _ _

private theorem terminal_le : ‖D12.terminal L p x‖ ≤ 1 := by
  have hs := zero_lt_one.trans_le (scale_one L p x)
  rw [D12.terminal, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs,
    inv_mul_le_iff₀ hs, mul_one]
  exact restore_le ..

private theorem left_sq : ‖D12.left‖ ^ 2 = 3/5 := by
  rw [D12.left, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num)]

private theorem right_sq : ‖D12.right‖ ^ 2 = 2/5 := by
  rw [D12.right, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num)]

theorem u_le : ‖u L p x‖ ≤ 1 := by
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) zero_le_one two_ne_zero).mp
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖D12.left‖ ^ 2 + ‖D12.right • D12.initial L p x‖ ^ 2 ≤ _
  rw [left_sq, norm_smul, D12.initial, PiLp.norm_single, norm_one, mul_one, right_sq]
  norm_num

theorem v_le : ‖v L p x‖ ≤ 1 := by
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) zero_le_one two_ne_zero).mp
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖D12.left / (D12.S₀ L p x : ℂ)‖ ^ 2 + ‖D12.right • D12.terminal L p x‖ ^ 2 ≤ _
  have hs := scale_one L p x
  have h₁ : ‖D12.left / (D12.S₀ L p x : ℂ)‖ ≤ ‖D12.left‖ := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hs)]
    exact div_le_self (norm_nonneg _) hs
  have h₂ : ‖D12.right • D12.terminal L p x‖ ≤ ‖D12.right‖ := by
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (terminal_le L p x)
  refine (add_le_add (pow_le_pow_left₀ (norm_nonneg _) h₁ 2)
    (pow_le_pow_left₀ (norm_nonneg _) h₂ 2)).trans ?_
  rw [left_sq,right_sq]
  norm_num

private theorem budget_exp (N : ℕ) {α : ℝ} (hα : 0 < α) :
    D12.budget N α ≤ Real.exp (N * (1 + |Real.log α|)) := by
  have hu : max 1 |α⁻¹| ≤ Real.exp |Real.log α| := by
    apply max_le (Real.one_le_exp_iff.mpr (abs_nonneg _))
    rw [abs_inv, abs_of_pos hα]
    calc
      _ = Real.exp (-Real.log α) := by rw [Real.exp_neg, Real.exp_log hα]
      _ ≤ _ := Real.exp_le_exp.mpr (neg_le_abs _)
  rw [mul_add, mul_one, Real.exp_add, Real.exp_nat_mul]
  exact mul_le_mul (Real.add_one_le_exp _) (pow_le_pow_left₀ (by positivity) hu _)
    (by positivity) (Real.exp_pos _).le

private theorem scale_exp (N A R : ℕ) (C t α : ℝ)
    (hα : 0 < α) (ht : 1 ≤ t) (hn : (N : ℝ) ≤ A * ((max C 0 + 2) * t)) :
    5 * D12.budget N α ≤ Real.exp ((Real.log 5 + 2 * ((A : ℝ) + 1) * (max 0 C + 1) *
      (1 + R + |Real.log α|)) * t) := by
  have hc := le_max_left (0 : ℝ) C
  have ht0 := zero_le_one.trans ht
  have hN : (N : ℝ) ≤ 2 * ((A : ℝ) + 1) * (max 0 C + 1) * t := by
    rw [max_comm, ← mul_assoc] at hn
    apply hn.trans
    apply mul_le_mul_of_nonneg_right _ ht0
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) A) hc]
  calc
    _ ≤ 5 * Real.exp (N * (1 + |Real.log α|)) :=
      mul_le_mul_of_nonneg_left (budget_exp N hα) (by norm_num)
    _ = Real.exp (Real.log 5 + N * (1 + |Real.log α|)) := by
      rw [Real.exp_add, Real.exp_log (by norm_num : (0:ℝ) < 5)]
    _ ≤ _ := by
      rw [add_mul, mul_right_comm _ (1 + (R : ℝ) + _)]
      apply Real.exp_le_exp.mpr
      exact add_le_add (le_mul_of_one_le_right (Real.log_nonneg (by norm_num)) ht)
        (mul_le_mul hN (add_le_add_left (le_add_of_nonneg_right (Nat.cast_nonneg R)) _)
          (by positivity) ((Nat.cast_nonneg _).trans hN))

theorem scale_le (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)
    (hx : OK (plan hd Q ε h).K ε p x) :
    scale (plan hd Q ε h) p x ≤ Real.exp ((plan hd Q ε h).K.CQs p.B p.Ccap * scaleL x.n x.s) := by
  have hc := (CA2.fits (A := (plan hd Q ε h).charge) hx le_rfl).2
  obtain ⟨_,_,_,_,_,_,_,hs,hs',_⟩ := hx
  have ht := AH.one_le_scaleL (n := x.n) hs hs'
  refine scale_exp (depth (plan hd Q ε h) p x) (plan hd Q ε h).charge (D0.roles d)
    p.Ccap _ _ (D0.attenuation_bounds hd ε h p.B).1 ht ?_
  rw [depth, Nat.cast_mul]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact (Nat.cast_le.mpr hc).trans
    ((le_add_of_nonneg_right zero_le_one).trans (AH.cast_ceil_add_one_le _ ht))

/-! ## First chronological block -/

private theorem diagonal_le {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (a : ℂ) (M : F →L[ℂ] F) (C : ℝ) (hc : 0 ≤ C) (ha : ‖a‖ ≤ C) (hm : ‖M‖ ≤ C) :
    ‖D12.diagonal a M‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun z => ?_
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp
  rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2, mul_add,
    ← mul_pow, ← mul_pow, D12.diagonal_apply]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg (a * z.fst))
    (by rw [norm_mul]; exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)) 2)
    (pow_le_pow_left₀ (norm_nonneg (M z.snd)) ((M.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hm (norm_nonneg _))) 2)

theorem block_le {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (W : ℂ) (i : ℕ) (M : F →L[ℂ] F) (C : ℝ) (hc : 1 ≤ C) (hw : ‖W‖ ≤ 2) (hm : ‖M‖ ≤ C) :
    ‖D12.block W i M‖ ≤ C := by
  unfold D12.block
  split
  · refine diagonal_le _ _ _ (zero_le_one.trans hc) (le_trans ?_ hc) ?_
    · rw [norm_div]
      have ht := norm_sub_le (1 : ℂ) W
      norm_num at ht ⊢
      linarith
    · rw [norm_smul]
      refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans hm
      rw [norm_div]
      norm_num
      linarith
  · exact diagonal_le _ _ _ (zero_le_one.trans hc) (by simpa using hc) hm

/-! ## Partial injections on the entire bank -/

open D11 (Bank State Act Column)

private theorem write_inj {A : Type} [DecidableEq A] (w : D11.Write A) {B C D : A → D11.Cell}
    (hb : w.apply B = some D) (hc : w.apply C = some D) : B = C := by
  cases w with
  | early i u v =>
    simp only [D11.Write.apply, Option.ite_none_right_eq_some, Option.some.injEq] at hb hc
    have he := hb.2.trans hc.2.symm
    funext j
    by_cases h : j = i
    · subst j
      have e := congrFun he i
      simp only [Function.update_self, Prod.mk.injEq] at e
      exact Prod.ext (hb.1.trans hc.1.symm) e.2
    · simpa only [Function.update_of_ne h] using congrFun he j
  | late i u v =>
    simp only [D11.Write.apply, Option.ite_none_right_eq_some, Option.some.injEq] at hb hc
    have he := hb.2.trans hc.2.symm
    funext j
    by_cases h : j = i
    · subst j
      have e := congrFun he i
      simp only [Function.update_self, Prod.mk.injEq] at e
      exact Prod.ext e.1 (hb.1.trans hc.1.symm)
    · simpa only [Function.update_of_ne h] using congrFun he j

private theorem writes_inj {A : Type} [DecidableEq A] (ws : List (D11.Write A))
    {B C D : A → D11.Cell} (hb : ws.foldlM D11.Write.apply B = some D)
    (hc : ws.foldlM D11.Write.apply C = some D) : B = C := by
  induction ws generalizing B C with
  | nil => exact Option.some.inj (hb.trans hc.symm)
  | cons w ws ih =>
    rw [List.foldlM_cons] at hb hc
    obtain ⟨B',hB,hb'⟩ := Option.bind_eq_some_iff.mp hb
    obtain ⟨C',hC,hc'⟩ := Option.bind_eq_some_iff.mp hc
    rw [ih hb' hc'] at hB
    exact write_inj w hB hC

private theorem factor_le (a : D11.Des L p x) (v : x.V) :
    ‖D11.factor L p x a v‖ ≤ 1 := by
  unfold D11.factor
  cases (D11.probes L p x).toList.find? (fun z => D11.desc L p x z == some a) with
  | none => simp
  | some z => simp only [Option.map_some,Option.getD_some,D11.Probe.u]; split <;> simp

private def before (k : ReqKind) (v : x.V) (a : Act L p x) (B : Bank L p x) :
    Bank L p x × ℂ :=
  match k with
  | .f13 => D11.default13 L p x v B
  | .r14 => (B,D11.default14 L p x v B (a.writes.map D11.Write.addr))
  | _ => (B,1)

private theorem before_inj (k : ReqKind) (v : x.V) (a : Act L p x) :
    Function.Injective (fun B => (before L p x k v a B).1) := by
  intro B C h
  cases k with
  | f13 =>
    funext j
    have e := congrFun h j
    simp only [before,D11.default13] at e
    split at e
    · exact Prod.ext (by simpa using congrArg D11.freeze (congrArg Prod.fst e)) (Prod.mk.inj e).2
    · exact e
  | _ => exact h

private theorem before_le (k : ReqKind) (v : x.V) (a : Act L p x) (B : Bank L p x) :
    ‖(before L p x k v a B).2‖ ≤ 1 := by
  cases k with
  | f13 | r14 =>
    simp only [before,D11.default13,D11.default14,norm_prod]
    refine prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
    split
    · exact factor_le L p x _ _
    · simp
  | _ => simp [before]

private theorem act_spec (k : ReqKind) (v : x.V) (a : Act L p x) (B C : Bank L p x) (r : RPol)
    (ha : D11.applyAction L p x k v a B = some (C,r)) :
    a.writes.foldlM D11.Write.apply (before L p x k v a B).1 = some C ∧
    r = MvPolynomial.C (before L p x k v a B).2 * a.weight := by
  simp only [D11.applyAction, guard, Option.bind_eq_bind, pure] at ha
  split at ha
  · simp only [Option.bind_some] at ha
    change (a.writes.foldlM D11.Write.apply (before L p x k v a B).1).bind
      (fun z => some (z,MvPolynomial.C (before L p x k v a B).2 * a.weight)) = some (C,r) at ha
    obtain ⟨_,hz,he⟩ := Option.bind_eq_some_iff.mp ha
    cases he
    exact ⟨hz,rfl⟩
  · contradiction

private theorem shift_spec (k : ReqKind) (v : x.V) (q : ℕ) (α : ℂ) (a : Act L p x)
    (z z' : State L p x) (r : RPol) (ha : D11.shift L p x α k v q z a = some (z',r)) :
    z'.1.val = z.1.val + q ∧
    a.writes.foldlM D11.Write.apply (before L p x k v a z.2).1 = some z'.2 ∧
    r = MvPolynomial.C (((p.B : ℂ)*α)^q) *
      (MvPolynomial.C (before L p x k v a z.2).2 * a.weight) := by
  unfold D11.shift at ha
  split at ha
  · cases e : D11.applyAction L p x k v a z.2 with
    | none => rw [e] at ha; contradiction
    | some b =>
      obtain ⟨B,s⟩ := b
      rw [e] at ha
      cases ha
      obtain ⟨hf,he⟩ := act_spec L p x k v a z.2 B s e
      exact ⟨rfl,hf,congrArg (_ * ·) he⟩
  · contradiction

/-! ## Sparse composition and norm estimates

Specialize the private coordinate on every coefficient. This commutes
with multiplication along a column, including before the last trial.
-/

variable (y : Fin 6 → ℂ)

def ev : RPol →ₐ[ℂ] ℂ := (MvPolynomial.aeval y).comp AH.setE1

@[simp] theorem ev_C (z : ℂ) : ev y (MvPolynomial.C z) = z := by
  simp only [ev,AlgHom.comp_apply,AH.N.rd5i_setE1_C,MvPolynomial.aeval_C]
  rfl

section Sparse
set_option linter.unusedSectionVars false
variable {S : Type} [Fintype S] [DecidableEq S]

def vec (l : List (S × RPol)) : EuclideanSpace ℂ S :=
  D12.vector y (l.map fun z => (z.1,AH.setE1 z.2))

def mat (f : S → List (S × RPol)) :
    EuclideanSpace ℂ S →L[ℂ] EuclideanSpace ℂ S :=
  D12.matrix y (fun i => (f i).map fun z => (z.1,AH.setE1 z.2))

private theorem mat_apply (f : S → List (S × RPol)) (z : EuclideanSpace ℂ S) :
    mat y f z = ∑ i, z i • vec y (f i) := D12.matrix_apply ..

private theorem single (f : S → List (S × RPol)) (s : S) :
    mat y f (EuclideanSpace.single s 1) = vec y (f s) := D12.matrix_single ..

@[simp] private theorem vec_nil : vec y ([] : List (S × RPol)) = 0 := rfl

private theorem vec_cons (s : S) (r : RPol) (l : List (S × RPol)) :
    vec y ((s,r)::l) = ev y r • EuclideanSpace.single s (1 : ℂ) + vec y l := by
  simp [vec, D12.vector, ev]

private theorem vec_append (l r : List (S × RPol)) :
    vec y (l ++ r) = vec y l + vec y r := by
  simp [vec,D12.vector]

private theorem mat_append (f g : S → List (S × RPol)) :
    mat y (fun i => f i ++ g i) = mat y f + mat y g := by
  apply ContinuousLinearMap.ext
  intro z
  simp only [_root_.add_apply,mat_apply,vec_append,smul_add,sum_add_distrib]

private theorem mat_nil : mat y (fun _ : S => []) = 0 := by
  apply ContinuousLinearMap.ext
  intro z
  simp [mat_apply]

private theorem vec_scale (c : RPol) (l : List (S × RPol)) :
    vec y (l.map fun z => (z.1,c*z.2)) = ev y c • vec y l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rcases a with ⟨s,r⟩
    simp only [List.map_cons,vec_cons,ih,smul_add,map_mul,mul_smul]

/-- AHCounter.lean:163–194 with a general finite alphabet, and one
common bound on the nonzero coefficients. -/
private theorem partial_le (f : S → Option (S × RPol)) (C : ℝ) (hc : 0 ≤ C)
    (hi : ∀ i j t a b, f i = some (t,a) → f j = some (t,b) → i = j)
    (hb : ∀ i t a, f i = some (t,a) → ‖ev y a‖ ≤ C) :
    ‖mat y (fun i => (f i).toList)‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun z => ?_
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp
  rw [mat_apply, AH.norm_sq_sum_of_orthogonal (𝕜 := ℂ), mul_pow, EuclideanSpace.norm_sq_eq,
    Finset.mul_sum]
  · refine sum_le_sum fun i _ => ?_
    rw [norm_smul, mul_pow, mul_comm]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply pow_le_pow_left₀ (norm_nonneg _)
    cases h : f i with
    | none => simpa using hc
    | some r =>
      rcases r with ⟨t,a⟩
      simpa [vec_cons, norm_smul] using hb i t a h
  · intro i j hij
    cases h : f i with
    | none => simp
    | some r =>
      rcases r with ⟨t,a⟩
      cases e : f j with
      | none => simp
      | some r =>
        rcases r with ⟨s,b⟩
        have hne : s ≠ t := by
          rintro rfl
          exact hij (hi _ _ _ _ _ h e)
        simp only [Option.toList_some, vec_cons, vec_nil, add_zero, inner_smul_left,
          inner_smul_right, EuclideanSpace.inner_single_right]
        simp [hne]

end Sparse

private theorem mat_shift (k : ReqKind) (v : x.V) (q : ℕ) (α : ℂ) (a : Act L p x) :
    ‖mat y (fun z => (D11.shift L p x α k v q z a).toList)‖ ≤
      ‖(p.B : ℂ) * α‖^q * ‖ev y a.weight‖ := by
  refine partial_le y (fun z => D11.shift L p x α k v q z a) _ (by positivity) ?_ ?_
  · intro i j t b c hb hc
    obtain ⟨hi,hf,_⟩ := shift_spec L p x k v q α a _ _ _ hb
    obtain ⟨hj,hg,_⟩ := shift_spec L p x k v q α a _ _ _ hc
    exact Prod.ext (Fin.ext (Nat.add_right_cancel (hi.symm.trans hj)))
      (before_inj L p x k v a (writes_inj _ hf hg))
  · intro i t b hb
    rw [(shift_spec L p x k v q α a _ _ _ hb).2.2, map_mul, map_mul, ev_C, ev_C,
      norm_mul, norm_pow, norm_mul (before L p x k v a i.2).2]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (norm_nonneg _) (before_le L p x k v a i.2)) (by positivity)

private theorem vec_advance (f : State L p x → Column L p x) (l : Column L p x) :
    vec y (D11.advance L p x f l) = mat y f (vec y l) := by
  induction l with
  | nil => simp [D11.advance]
  | cons a l ih =>
    rcases a with ⟨s,r⟩
    simp only [D11.advance, List.flatMap_cons, vec_append, vec_scale, vec_cons, map_add,
      map_smul, single]
    exact congrArg (_ + ·) ih

private theorem mat_advance (f g : State L p x → Column L p x) :
    mat y (fun z => D11.advance L p x f (g z)) = (mat y f).comp (mat y g) := by
  apply ContinuousLinearMap.ext
  intro z
  simp only [mat_apply, ContinuousLinearMap.comp_apply, map_sum, map_smul, vec_advance]

def mass {A : Type} (l : List (D11.Action A)) : ℝ :=
  (l.map fun a => ‖ev y a.weight‖).sum

@[simp] theorem mass_nil {A : Type} : mass y ([] : List (D11.Action A)) = 0 := rfl

@[simp] theorem mass_cons {A : Type} (a : D11.Action A) (l : List (D11.Action A)) :
    mass y (a :: l) = ‖ev y a.weight‖ + mass y l := by simp [mass]

theorem mass_append {A : Type} (l r : List (D11.Action A)) :
    mass y (l ++ r) = mass y l + mass y r := by simp [mass]

theorem mass_nonneg {A : Type} (l : List (D11.Action A)) : 0 ≤ mass y l := by
  induction l with
  | nil => simp
  | cons a l ih => rw [mass_cons]; exact add_nonneg (norm_nonneg _) ih

private theorem mat_many (k : ReqKind) (v : x.V) (q : ℕ) (α : ℂ) (as : List (Act L p x)) :
    ‖mat y (fun z => as.filterMap (D11.shift L p x α k v q z))‖ ≤
      ‖(p.B : ℂ) * α‖^q * mass y as := by
  induction as with
  | nil => simp [mat_nil]
  | cons a as ih =>
    have he (z : State L p x) :
        (a :: as).filterMap (D11.shift L p x α k v q z) =
          (D11.shift L p x α k v q z a).toList ++ as.filterMap (D11.shift L p x α k v q z) := by
      simp only [List.filterMap_cons]
      cases D11.shift L p x α k v q z a <;> rfl
    simp only [he,mat_append,mass_cons,mul_add]
    exact (norm_add_le _ _).trans (add_le_add (mat_shift L p x y k v q α a) ih)

/-! ## One proposal inverse per simultaneous string -/

private theorem mass_product_cons {A : Type} (l : List (D11.Action A))
    (ls : List (List (D11.Action A))) :
    mass y ((D4.product (l :: ls)).map D11.Action.combine) =
      mass y l * mass y ((D4.product ls).map D11.Action.combine) := by
  have h (a : D11.Action A) (bs : List (List (D11.Action A))) :
      mass y ((bs.map (a :: ·)).map D11.Action.combine) =
        ‖ev y a.weight‖ * mass y (bs.map D11.Action.combine) := by
    induction bs with
    | nil => simp
    | cons b bs ih =>
      simp only [List.map_cons,mass_cons,ih,mul_add]
      simp [D11.Action.combine]
  induction l with
  | nil => simp [D4.product]
  | cons a l ih =>
    rw [mass_cons,add_mul,← ih,D4.product,List.flatMap_cons,List.map_append,mass_append,h]
    rfl

private theorem total_length (ls : List (Code d)) :
    (ls.map List.length).sum ≤ (List.intercalate [Fin.last (d+1)] ls).length := by
  induction ls with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b bs =>
      rw [List.intercalate_cons_cons,List.length_append,List.length_append,
        List.map_cons,List.sum_cons]
      omega

private theorem simultaneous {A : Type} (f : Code d → List (D11.Action A)) (D : ℝ)
    (hD : 1 ≤ D) (ls : List (Code d)) (hf : ∀ s ∈ ls, mass y (f s) ≤ D ^ s.length) :
    mass y ((D4.product (ls.map f)).map D11.Action.combine) ≤
      D ^ (ls.map List.length).sum := by
  induction ls with
  | nil => simp [D4.product, D11.Action.combine]
  | cons a ls ih =>
    rw [List.map_cons,mass_product_cons,List.map_cons,List.sum_cons,pow_add]
    exact mul_le_mul (hf _ List.mem_cons_self)
      (ih fun t ht => hf _ (List.mem_cons_of_mem _ ht)) (mass_nonneg ..) (by positivity)

variable (η : Ω L p x) (Hh : D11.Priorities x m)

private theorem selected_le (g : D11.Context x) (b : Trial) (s : Code d)
    (D : ℝ) (hD : 1 ≤ D)
    (hmenu : ∀ t ∈ D11.pieces s, t ≠ [] → D11.success L p x η g b t = true →
      mass y (D11.menu Q L p x η Hh g b t) ≤ D ^ t.length) :
    mass y (D11.selected Q L p x η Hh g b s) ≤ D ^ s.length := by
  unfold D11.selected
  split
  · next h =>
    obtain ⟨hh,⟨_,hempty,_,he⟩,_⟩ := h
    have hs := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hh).2
    refine (simultaneous y _ _ hD _ ?_).trans (pow_le_pow_right₀ hD
      ((total_length _).trans (congrArg List.length he.symm).le))
    intro t ht
    have hn : t ≠ [] := fun hz => hempty (hz ▸ ht)
    exact hmenu _ ht hn (by simpa [hn] using hs t ht)
  · rw [mass_nil]; positivity

private theorem trial_le (g : D11.Context x) (b : Trial) (s : Code d)
    (D : ℝ) (hD : 1 ≤ D) (hprice : ‖(p.B : ℂ) * (L.atten p.B : ℂ)‖ * D ≤ 1/16)
    (hmenu : D11.hit L p x η g b s = true → ∀ t : Code d, t ≠ [] → D11.success L p x η g b t = true →
      mass y (D11.menu Q L p x η Hh g b t) ≤ D ^ t.length) :
    ‖mat y (D11.trial Q L p x η (L.atten p.B) Hh g b s)‖ ≤
      if D11.hit L p x η g b s then 1 + 1/16 else 1 := by
  have h₀ := mat_shift L p x y (trialKind b) g.site 0 (L.atten p.B) ⟨[],1⟩
  simp only [pow_zero,map_one,norm_one,mul_one] at h₀
  change ‖mat y (fun z => (D11.shift L p x (L.atten p.B) (trialKind b) g.site 0 z ⟨[],1⟩).toList ++
    (D11.selected Q L p x η Hh g b s).filterMap
      (D11.shift L p x (L.atten p.B) (trialKind b) g.site s.length z))‖ ≤ _
  rw [mat_append]
  refine (norm_add_le _ _).trans ((add_le_add h₀
    (mat_many L p x y _ _ _ _ _)).trans ?_)
  split
  · next hh =>
    have hpos : 1 ≤ s.length := by
      cases s with
      | nil => simp [D11.hit,firstPiece] at hh
      | cons => simp
    apply add_le_add le_rfl
    refine (mul_le_mul_of_nonneg_left
      (selected_le Q L p x y η Hh g b s D hD fun t _ => hmenu hh t) (by positivity)).trans ?_
    rw [← mul_pow]
    have hnon := mul_nonneg (norm_nonneg ((p.B : ℂ) * (L.atten p.B : ℂ))) (zero_le_one.trans hD)
    exact (pow_le_pow_of_le_one hnon (hprice.trans (by norm_num)) hpos).trans
      (by rwa [pow_one])
  · next hh =>
    simp [D11.selected,hh]

private theorem fold_le (n : ℕ) (pre : Option x.V) (v : x.V) (ℓ : Letter d)
    (X : D11.Letters p x) (o : D11.Reports x)
    (C : ℝ) (hc : 1 ≤ C)
    (ht : ∀ b g, D11.context x n pre v ℓ o b = some g →
      ‖mat y (D11.trial Q L p x η (L.atten p.B) Hh g b (List.ofFn (X b).2))‖ ≤ C)
    (bs : List Trial) (f : State L p x → Column L p x) :
    ‖mat y (fun z =>
      bs.foldl (D11.block Q L p x η (L.atten p.B) Hh n pre v ℓ X o) (f z))‖ ≤
      C ^ bs.length * ‖mat y f‖ := by
  induction bs generalizing f with
  | nil => simp
  | cons b bs ih =>
    rw [List.length_cons,pow_succ,mul_assoc]
    simp only [List.foldl_cons]
    refine (ih _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    cases he : D11.context x n pre v ℓ o b with
    | none => simpa only [D11.block,he] using le_mul_of_one_le_left (norm_nonneg (mat y f)) hc
    | some g =>
      simp only [D11.block,he,mat_advance]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (ht b g he) (norm_nonneg _))

theorem local_le (n : ℕ) (pre : Option x.V) (v : x.V) (ℓ : Letter d)
    (X : D11.Letters p x) (o : D11.Reports x)
    (D : ℝ) (hD : 1 ≤ D) (hprice : ‖(p.B : ℂ) * (L.atten p.B : ℂ)‖ * D ≤ 1/16)
    (hmenu : D11.localHit L p x η n pre v ℓ X o = true →
      ∀ (g : D11.Context x) (b : Trial) (t : Code d),
      t ≠ [] → D11.success L p x η g b t = true →
      mass y (D11.menu Q L p x η Hh g b t) ≤ D ^ t.length) :
    ‖D12.matrix y (D11.localStep Q L p x η (L.atten p.B) Hh n pre v ℓ X o)‖ ≤
      if D11.localHit L p x η n pre v ℓ X o then 2 else 1 := by
  let C : ℝ := if D11.localHit L p x η n pre v ℓ X o then 1 + 1/16 else 1
  have hc : 1 ≤ C := by unfold C; split <;> norm_num
  have ht (b : Trial) (g : D11.Context x) (hg : D11.context x n pre v ℓ o b = some g) :
      ‖mat y (D11.trial Q L p x η (L.atten p.B) Hh g b (List.ofFn (X b).2))‖ ≤ C := by
    have hhit (hh : D11.hit L p x η g b (List.ofFn (X b).2) = true) :
        D11.localHit L p x η n pre v ℓ X o = true :=
      List.any_eq_true.mpr ⟨b,List.mem_finRange _,by simp [hg,hh]⟩
    apply (trial_le Q L p x y η Hh g b _ D hD hprice (fun hh => hmenu (hhit hh) g b)).trans
    split
    · next hh => simp [C,hhit hh]
    · exact hc
  have hi : ‖mat y (fun z : State L p x => [(z,1)])‖ ≤ 1 := by
    refine partial_le y (fun z => some (z,1)) 1 zero_le_one ?_ ?_
    · rintro _ _ _ _ _ h h'; cases h; cases h'; rfl
    · rintro _ _ _ h; cases h; simp
  refine (fold_le Q L p x y η Hh n pre v ℓ X o C hc ht (List.finRange (4+4))
    (fun z => [(z,1)])).trans ?_
  refine (mul_le_of_le_one_right (by positivity) hi).trans ?_
  rw [List.length_finRange]
  unfold C
  split <;> norm_num

/-! ## Counting auxiliary instructions on arbitrary reports

For a successful code, both the centre and the marked start belong
to the decoded suffix. The unary radius and the binary rank of the
probe together fit in the same string (D11:233–251,286–295,641–677).
-/

private def sites (u : x.V) (s : Code d) : Finset x.V :=
  (range (s.length+1)).biUnion fun n => (AH.decode x.P u (s.drop n)).toFinset

private theorem sites_card (u : x.V) (s : Code d) :
    (sites x u s).card ≤ (s.length+1)^2 := by
  unfold sites
  rw [sq]
  refine (card_biUnion_le_card_mul _ _ (s.length+1) ?_).trans (by rw [card_range])
  intro n _
  exact (List.toFinset_card_le _).trans ((AH.decode_length_le ..).trans
    (Nat.add_le_add_right (by rw [List.length_drop]; omega) 1))

private theorem sites_mem (u : x.V) (a w : Code d) :
    (AH.decode x.P u w).toFinset ⊆ sites x u (a ++ w) := by
  intro v hv
  refine mem_biUnion.mpr ⟨a.length,mem_range.mpr (by simp),?_⟩
  simpa using hv

private theorem flat_length {A B : Type} (f : A → List B) (l : List A) (a : A) (ha : a ∈ l) :
    (f a).length ≤ (l.flatMap f).length := by
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append]
    rcases List.mem_cons.mp ha with rfl|h
    · omega
    · exact (ih h).trans (Nat.le_add_left _ _)

private theorem bounce_length (u : x.V) (bs : D5.Bits) :
    bs.length ≤ (bs.flatMap (D10.bounce x u)).length := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have h : 1 ≤ (D10.bounce x u b).length := by
      simp only [D10.bounce]
      split <;> simp
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    omega

private theorem contour_length (u : x.V) (bs : D5.Bits) (w : Code d) :
    bs.length ≤ (D10.contour x u bs w).length := by
  unfold D10.contour
  rw [List.length_append]
  apply le_trans _ (Nat.le_add_right _ _)
  apply le_trans _ (bounce_length x u _)
  rw [List.length_append]
  omega

private theorem walk_spec (u : x.V) (S : Finset x.V) (w : Code d)
    (h : D11.planWalk p x u S = some w) : S ⊆ (AH.decode x.P u w).toFinset := by
  unfold D11.planWalk at h
  exact (of_decide_eq_true (List.mem_filter.mp (List.argmin_mem h)).2).2.1

private theorem aux_spec (g : D11.Context x) (s : Code d) (mode : D11.Mode)
    (a : D11.Probe x.V) (u : x.V) (seg : List x.V)
    (h : D11.auxCode L p x g mode a u seg = some s) :
    u ∈ sites x g.site s ∧ a.center ∈ sites x g.site s ∧
      (D11.spelling L p x a).length ≤ s.length := by
  let e := (a.center,D10.Kind.descriptor,D11.spelling L p x a)
  let S := insert g.site seg.toFinset ∪ ({u} : Finset x.V) ∪ ([e].map Prod.fst).toFinset
  let sec (v : x.V) := D10.sectionBits
    ⟨decide (v ∈ insert g.site seg.toFinset),decide (v ∈ ({u} : Finset x.V)),
      (([e].filter fun z => z.1 == v).map Prod.snd)⟩
  unfold D11.auxCode D11.frame at h
  obtain ⟨w,hw,hs⟩ := Option.bind_eq_some_iff.mp h
  have hsub := walk_spec p x g.site S w hw
  have hu := hsub (show u ∈ S by simp [S])
  have hc := hsub (show a.center ∈ S by simp [S,e])
  let vs := (AH.decode x.P g.site w).dedup
  let data := vs.flatMap sec ++ D11.modeBits mode ++ vs.flatMap (fun _ => [])
  have he : D10.contour x g.site data w = s := Option.some.inj hs
  rw [← he]
  refine ⟨sites_mem x _ _ _ hu,sites_mem x _ _ _ hc,?_⟩
  refine le_trans ?_ (contour_length x g.site data w)
  have hm : a.center ∈ vs := List.mem_dedup.mpr (List.mem_toFinset.mp hc)
  have hd := flat_length sec vs _ hm
  have hb : (D11.spelling L p x a).length ≤ (sec a.center).length := by
    simp [sec,e,D10.sectionBits,D10.entryBits]
    omega
  have ht := hb.trans hd
  unfold data
  rw [List.length_append,List.length_append]
  omega

private def rank (a : D11.Probe x.V) : ℕ :=
  D11.testRank L p x (D11.testGroup L p x a) a

private theorem probes_card (u : x.V) (s : Code d) :
    ((D11.probes L p x).filter fun a =>
      a.center ∈ sites x u s ∧ (D11.spelling L p x a).length ≤ s.length).card ≤
      (s.length + 1)^2 * ((s.length + 1) * (2 * 2 ^ s.length)) := by
  let T := sites x u s ×ˢ range (s.length + 1) ×ˢ (univ : Finset Bool) ×ˢ range (2 ^ s.length)
  apply le_trans (b := T.card)
  · apply card_le_card_of_injOn (fun a => (a.center,a.radius,a.full,rank L p x a))
    · intro a ha
      obtain ⟨_,hc,hs⟩ := mem_filter.mp ha
      change (a.center,a.radius,a.full,rank L p x a) ∈ T
      simp only [T,mem_product,mem_range,mem_univ]
      have hl : a.radius + ((Nat.digits 2 (rank L p x a)).length + 1) + 1 ≤ s.length := by
        simpa [D11.spelling,D5.tally,rank] using hs
      refine ⟨hc,by omega,trivial,?_⟩
      exact (Nat.lt_base_pow_length_digits (by decide : 1 < 2)).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega))
    · intro a ha b hb he
      simp only [Prod.mk.injEq] at he
      obtain ⟨h₁,h₂,h₃,h₄⟩ := he
      unfold rank at h₄
      have hg : D11.testGroup L p x a = D11.testGroup L p x b := by
        simp only [D11.testGroup,h₁,h₂,h₃]
      rw [hg] at h₄
      have ha' : a ∈ D11.testGroup L p x b := mem_filter.mpr ⟨(mem_filter.mp ha).1,h₁,h₂,h₃⟩
      have hb' : b ∈ D11.testGroup L p x b := mem_filter.mpr ⟨(mem_filter.mp hb).1,rfl,rfl,rfl⟩
      exact D11.testRank_inj L p x ha' hb' h₄
  · simp only [T,card_product,card_range,card_univ,Fintype.card_bool]
    exact Nat.mul_le_mul_right _ (sites_card x u s)

private theorem u_prod (a : D11.Probe x.V) (l : List x.V) : ‖(l.map a.u).prod‖ ≤ 1 := by
  induction l with
  | nil => simp
  | cons z zs ih =>
    rw [List.map_cons,List.prod_cons,norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) ?_).trans ih
    unfold D11.Probe.u
    split <;> simp

private theorem aux_factor (a : D11.Probe x.V) (j : D11.Des L p x) (v u : x.V)
    (l : List x.V) (mode : D11.Mode) : ‖D11.auxFactor L p x η a j v u l mode‖ ≤ 1 := by
  have hb (z : x.V) : ‖a.b z‖ ≤ 1 := by
    unfold D11.Probe.b D11.Probe.u
    split <;> simp
  have hu := u_prod x a l.tail
  have hr : ‖a.b u‖ * ‖(l.tail.map a.u).prod‖ ≤ 1 :=
    (mul_le_of_le_one_left (norm_nonneg _) (hb _)).trans hu
  cases mode <;> simp only [D11.auxFactor, norm_mul, D7.phase, norm_unitRoot, mul_one]
  · exact hr
  · exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hb _)).trans hr
  all_goals exact hb _

private theorem aux_mem (g : D11.Context x) (s : Code d) (mode : D11.Mode)
    (a : D11.Probe x.V) (u : x.V) (act : Act L p x)
    (ha : D11.auxiliary L p x η g s mode a u = some act) :
    u ∈ sites x g.site s ∧ a.center ∈ sites x g.site s ∧
      (D11.spelling L p x a).length ≤ s.length ∧ ‖ev y act.weight‖ ≤ 1 := by
  simp only [D11.auxiliary,guard,Option.bind_eq_bind,pure,Option.bind_eq_some_iff] at ha
  obtain ⟨j,_,l,_,t,_,r,hr,he⟩ := ha
  split at hr
  · next hc =>
    obtain ⟨hu,hc',ht⟩ := aux_spec L p x g s mode a u l hc
    cases he
    refine ⟨hu,hc',ht,?_⟩
    rw [ev_C]
    exact aux_factor L p x η _ _ _ _ _ _
  · contradiction

theorem mass_flat {A B : Type} (l : List B) (f : B → List (D11.Action A)) :
    mass y (l.flatMap f) = (l.map fun i => mass y (f i)).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.flatMap_cons,mass_append,ih,List.map_cons,List.sum_cons]

private theorem mass_filter {A B : Type} (l : List B) (f : B → Option (D11.Action A)) :
    mass y (l.filterMap f) = (l.map fun i => mass y (f i).toList).sum := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.filterMap_cons,List.map_cons,List.sum_cons]
    cases f i <;> simp [ih]

private theorem mass_mode (g : D11.Context x) (s : Code d) (mode : D11.Mode) :
    mass y ((D11.probes L p x).toList.flatMap fun a =>
      (D11.sources x a g.site mode).toList.filterMap (D11.auxiliary L p x η g s mode a)) ≤
      ((s.length + 1 : ℝ)^2 * ((s.length + 1) * (2 * 2 ^ s.length))) *
        (s.length + 1 : ℝ)^2 := by
  let U := sites x g.site s
  let good := fun a : D11.Probe x.V =>
    a.center ∈ U ∧ (D11.spelling L p x a).length ≤ s.length
  have hv : (U.card : ℝ) ≤ (s.length + 1 : ℝ)^2 := by exact_mod_cast sites_card x g.site s
  have hp : (((D11.probes L p x).filter good).card : ℝ) ≤
      (s.length + 1 : ℝ)^2 * ((s.length + 1) * (2 * 2 ^ s.length)) := by
    exact_mod_cast probes_card L p x g.site s
  rw [mass_flat,Finset.sum_map_toList]
  refine le_trans ?_ (mul_le_mul hp hv (Nat.cast_nonneg _) (by positivity))
  rw [← nsmul_eq_mul,← Finset.sum_const,Finset.sum_filter]
  refine sum_le_sum fun a _ => ?_
  rw [mass_filter,Finset.sum_map_toList]
  let V := D11.sources x a g.site mode
  have hsub : ((V.filter fun u => u ∈ U).card : ℝ) ≤ U.card := by
    exact_mod_cast card_le_card (show (V.filter fun u => u ∈ U) ⊆ U from
      fun _ hu => (mem_filter.mp hu).2)
  calc
    _ ≤ ∑ u ∈ V, if u ∈ U then (if good a then (1:ℝ) else 0) else 0 := by
      refine sum_le_sum fun u _ => ?_
      cases e : D11.auxiliary L p x η g s mode a u with
      | none => simp; split_ifs <;> norm_num
      | some act =>
        obtain ⟨hu,hc,hl,hb⟩ := aux_mem L p x y η g s mode a u act e
        simpa [show u ∈ U from hu,show good a from ⟨hc,hl⟩] using hb
    _ ≤ _ := by
      rw [← sum_filter, sum_const,nsmul_eq_mul]
      split <;> simp_all only [mul_one,mul_zero,le_refl]

private theorem aux_numeric (q : ℕ) (hq : 1 ≤ q) :
    3 * (((q + 1 : ℝ)^2 * ((q + 1) * (2 * 2 ^ q))) * (q + 1 : ℝ)^2) ≤ (384:ℝ)^q := by
  have hu : (q : ℝ) + 1 ≤ 2^q := by exact_mod_cast Nat.lt_two_pow_self (n := q)
  have hm : (6 : ℝ) ≤ 6^q := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 6) hq
  calc
    _ = 6 * ((q : ℝ)+1)^5 * 2^q := by ring
    _ ≤ 6^q * ((2:ℝ)^q)^5 * 2^q := by gcongr
    _ = _ := by rw [← pow_mul, Nat.mul_comm q 5, pow_mul, ← mul_pow, ← mul_pow]; norm_num

theorem lookup_aux_le (g : D11.Context x) (b : Trial) (s : Code d) (hs : s ≠ []) :
    mass y (D11.lookupAux L p x η g b s) ≤ (384:ℝ)^s.length := by
  rw [D11.lookupAux,mass_flat]
  refine le_trans ?_ (aux_numeric _ (List.length_pos_iff.mpr hs))
  have hm := mass_mode L p x y η g s
  have hn : 0 ≤ ((s.length + 1 : ℝ)^2 * ((s.length + 1) * (2 * 2 ^ s.length))) *
      (s.length + 1 : ℝ)^2 := by positivity
  cases trialKind b <;> simp only [D11.modes,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  · linarith [hm .flag]
  · linarith [hm .open13]
  · linarith [hm .single,hm .open14,hm .close14]
  · positivity

/-! ## Charges in a record frame

Names at one site form a list. Counting an occurrence in each vertex
section gives the length of the original list, even for repeated names.
-/

private theorem entry_length (l : List (D10.Kind × D5.Bits)) :
    l.length ≤ (l.flatMap D10.entryBits).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons,List.flatMap_cons,List.length_append,D10.entryBits]
    omega

private theorem count_names (l : D11.Names x) (S : Finset x.V)
    (hs : (l.map Prod.fst).toFinset ⊆ S) :
    (∑ v ∈ S, (l.filter fun z => z.1 == v).length) = l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : a.1 ∈ S := hs (by simp)
    have ht : (l.map Prod.fst).toFinset ⊆ S :=
      fun _ hv => hs (by simp [hv])
    have he (v : x.V) :
        ((a :: l).filter fun z => z.1 == v).length =
          (l.filter fun z => z.1 == v).length + if a.1 = v then 1 else 0 := by
      by_cases h : a.1 = v <;> simp [h]
    simp only [he,sum_add_distrib,ih ht,sum_ite_eq,if_pos ha,List.length_cons]

private theorem frame_bound (u : x.V) (U M : Finset x.V) (l : D11.Names x)
    (bs : D5.Bits) (extra : x.V → D5.Bits) (s : Code d)
    (hs : D11.frame p x u U M l bs extra = some s) :
    M.card + l.length + bs.length ≤ s.length := by
  unfold D11.frame at hs
  obtain ⟨w,hw,he⟩ := Option.bind_eq_some_iff.mp hs
  let vs := (AH.decode x.P u w).dedup
  let sec (v : x.V) := D10.sectionBits
    ⟨decide (v ∈ U),decide (v ∈ M),((l.filter fun z => z.1 == v).map Prod.snd)⟩
  have hsub := walk_spec p x u (U ∪ M ∪ (l.map Prod.fst).toFinset) w hw
  have hM : M ⊆ vs.toFinset := by
    intro v hv
    exact List.mem_toFinset.mpr (List.mem_dedup.mpr
      (List.mem_toFinset.mp (hsub (mem_union_left _ (mem_union_right _ hv)))))
  have hl : (l.map Prod.fst).toFinset ⊆ vs.toFinset := by
    intro v hv
    exact List.mem_toFinset.mpr (List.mem_dedup.mpr
      (List.mem_toFinset.mp (hsub (mem_union_right _ hv))))
  have hn : M.card + l.length ≤ (vs.flatMap sec).length := by
    rw [List.length_flatMap,← List.sum_toFinset _ (show vs.Nodup from List.nodup_dedup _)]
    conv_lhs => rhs; rw [← count_names x l vs.toFinset hl]
    refine (Nat.add_le_add_right (card_le_card hM) _).trans ?_
    have hone : vs.toFinset.card = ∑ _v ∈ vs.toFinset, (1 : ℕ) := by simp
    rw [hone]
    rw [← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    have h := entry_length ((l.filter fun z => z.1 == v).map Prod.snd)
    rw [List.length_map] at h
    simp only [sec,D10.sectionBits,List.length_cons,List.length_append]
    omega
  have he' : D10.contour x u (vs.flatMap sec ++ bs ++ vs.flatMap extra) w = s :=
    Option.some.inj he
  rw [← he']
  apply le_trans _ (contour_length x u _ w)
  rw [List.length_append,List.length_append]
  omega

variable (w : Word d x.t)

private theorem record_bound (r : D11.Record L p x) (s : Code d)
    (h : D11.recordCode L p x w r = some s) :
    (D11.marks L p x w r).card + r.neg.card + (D11.baseReads L x w r.parts).length +
      (D11.demands L p x w r).length + D8.zGrade r.parts ≤ s.length := by
  simp only [D11.recordCode] at h
  have he := frame_bound p x _ _ _ _ _ _ _ h
  simp only [List.length_append,List.length_map,Finset.length_toList,D5.fields,List.flatMap_cons,
    D5.tally,List.length_replicate,List.length_cons] at he
  omega

private theorem collision_norm (r : D11.Record L p x) :
    ‖D11.collisionFactor L p x w η r‖ ≤
      (2:ℝ) ^ ((D11.marks L p x w r).card + r.neg.card + (D11.baseReads L x w r.parts).length) := by
  have hm (l : List (ℕ × Tape)) :
      ‖(l.map fun a =>
        match D11.readAddr L p x w a with
        | some i => D7.W L p x η (.inr (.inr (.inl i)))
        | none => 0).prod‖ ≤ (2:ℝ)^l.length := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons,List.prod_cons,norm_mul,List.length_cons,pow_succ']
      refine mul_le_mul ?_ ih (norm_nonneg _) (by norm_num)
      split <;> simp [D7.W,SC.Phi.wV,norm_unitRoot]
  rw [D11.collisionFactor,pow_add,pow_add,norm_mul]
  refine mul_le_mul ?_ (hm _) (norm_nonneg _) (by positivity)
  simp [norm_prod,D7.sign,D7.W,SC.Phi.wV,norm_unitRoot]

private theorem consume_le (a : D11.Probe x.V) (want : Bool) :
    mass y (D11.consume L p x w η a want) ≤ 18 := by
  have hf : ‖D11.near13 x w a‖ ≤ 1 := by
    rw [D11.near13_eq]
    simp only [D11.preceding,D11.windowValues]
    simpa only [List.map_map,Function.comp_def] using u_prod x a
      ((List.range' (D11.atSite x w a.center - a.width)
        (min (D11.atSite x w a.center) a.width)).map (D6.vertex x w))
  have hb : ‖D11.near14 x w a‖ ≤ 1 := by
    rw [D11.near14_eq]
    simp only [D11.following,D11.windowValues]
    simpa only [List.map_map,Function.comp_def] using u_prod x a
      ((List.range' (D11.atSite x w a.center)
        (min (x.t + 1 - D11.atSite x w a.center) (a.width+1))).map (D6.vertex x w))
  unfold D11.consume
  cases D11.desc L p x a with
  | none => simp
  | some j =>
    let A := if a.full then D11.near14 x w a * (1 + star (D7.phase L p x η j)) else 1
    have hA : ‖A‖ ≤ 2 := by
      unfold A
      split
      · rw [norm_mul]
        refine (mul_le_of_le_one_left (norm_nonneg _) hb).trans ?_
        refine (norm_add_le _ _).trans ?_
        norm_num [D7.phase,norm_unitRoot]
      · norm_num
    have hu : ‖if want then D11.near13 x w a * A else 1 - D11.near13 x w a * A‖ ≤ 3 := by
      have hq : ‖D11.near13 x w a * A‖ ≤ 2 := by
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) hf).trans hA
      split
      · linarith
      · exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
    have hr : ‖if want then A else -A‖ ≤ 2 := by split <;> simpa using hA
    simp only [Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      mass_cons,mass_nil,ev_C,norm_mul,D7.W,SC.Phi.wV,norm_unitRoot,mul_one]
    norm_num only [Complex.norm_ofNat]
    unfold A at hr hu
    linarith

private theorem choices_le (ds : List (D11.Probe x.V × Bool)) :
    mass y ((D4.product (ds.map fun z => D11.consume L p x w η z.1 z.2)).map
      D11.Action.combine) ≤ (18:ℝ)^ds.length := by
  induction ds with
  | nil => simp [D4.product,D11.Action.combine]
  | cons z ds ih =>
    rw [List.map_cons,mass_product_cons,List.length_cons,pow_succ']
    exact mul_le_mul (consume_le L p x y η w z.1 z.2) ih (mass_nonneg ..) (by norm_num)

private theorem mass_designate (r : D11.Record L p x) :
    mass y (D11.designate Q L p x w η Hh r) ≤
      ‖ev y (D11.value Q L p x w η Hh r)‖ * 18 ^ (D11.demands L p x w r).length := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (choices_le L p x y η w (D11.demands L p x w r)) (norm_nonneg _))
  simp only [D11.designate,mass,List.map_map,Function.comp_def,map_mul,norm_mul,
    List.sum_map_mul_left]
  exact le_rfl

private def prio (g : D11.Context x) (s : Code d) (j : Fin x.t) : Fin m :=
  let k := AH.depKey x.P w j
  if k.1 ∈ (D11.seen x g s).image Prod.fst then Hh k else ⟨0,Nat.zero_lt_of_lt (Hh k).isLt⟩

private theorem record_mass (g : D11.Context x) (s : Code d) (r : D11.Record L p x)
    (hr : r ∈ D11.matching L p x w g s) :
    mass y (D11.designate Q L p x w η Hh r) ≤ 18 ^ s.length *
      ‖ev y (r.parts.map (jet Q L p x w (prio x Hh w g s) η)).prod‖ := by
  classical
  have h : D11.matchesReport L p x w g s r := of_decide_eq_true (List.mem_filter.mp hr).2
  have hq := record_bound L p x w r s h.2.2.2.2
  apply (mass_designate Q L p x y η Hh w r).trans
  unfold prio
  rw [D11.value]
  dsimp only
  rw [← h.2.2.1,map_mul,ev_C,norm_mul,mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine (mul_le_mul_of_nonneg_right (collision_norm L p x η w r) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
    (by norm_num : (2:ℝ) ≤ 18) _) (by positivity)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

private theorem sum_designate (g : D11.Context x) (s : Code d) (rs : List (D11.Record L p x))
    (hrs : ∀ r ∈ rs, r ∈ D11.matching L p x w g s) :
    mass y (rs.flatMap (D11.designate Q L p x w η Hh)) ≤
      18 ^ s.length * (rs.map fun r =>
        ‖ev y (r.parts.map (jet Q L p x w (prio x Hh w g s) η)).prod‖).sum := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    rw [List.flatMap_cons,mass_append,List.map_cons,List.sum_cons,mul_add]
    exact add_le_add (record_mass Q L p x y η Hh w g s r (hrs _ List.mem_cons_self))
      (ih fun a ha => hrs _ (List.mem_cons_of_mem _ ha))

/-! ## Uniform variation and compensation -/

variable (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)

theorem variation_aux : 384 ≤ D0.variation hd ε h := by
  have ht : (384 : ℕ) ≤ D0.trial hd ε := by
    have ha : 3 ≤ D0.roles d + 1 := by unfold D0.roles; omega
    have hb : (4:ℕ)^2 ≤ (d + 2)^(D0.radius hd ε + 2) :=
      (Nat.pow_le_pow_left (by omega : 4 ≤ d+2) 2).trans
        (Nat.pow_le_pow_right (by omega) (by omega))
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 8 ha) hb
  have hc : 1 ≤ D0.contour hd ε := Nat.succ_pos _
  have hb : (384:ℝ) ≤ (D0.trial hd ε : ℝ) * (D0.copies d + 1 : ℝ) :=
    (show (384:ℝ) ≤ D0.trial hd ε by exact_mod_cast ht).trans
      (le_mul_of_one_le_right (by positivity) (by simp))
  unfold D0.variation
  refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
  refine le_trans ?_ (pow_le_pow_right₀ ?_ hc)
  · rw [pow_one]
    exact hb.trans ((le_add_of_nonneg_left zero_le_one).trans
      (le_add_of_nonneg_right (abs_nonneg _)))
  · exact (le_add_of_nonneg_right (by positivity)).trans
      (le_add_of_nonneg_right (abs_nonneg _))

local notation "L₀" => (plan hd Q ε h)

/-- Bound on the sum within one realizing word, with multiplicities.
The factor 18 per letter covers all descriptor and collision choices. -/
def JetAt : Prop :=
  ∀ (η : Ω L₀ p x) (w : Word d x.t), x.P.live w →
  ∀ (ρ : Fin x.t → Fin m) (g : D11.Context x) (s : Code d), s ≠ [] →
    (((D11.matching L₀ p x w g s).map fun r =>
      ‖ev y (r.parts.map (jet Q L₀ p x w ρ η)).prod‖).sum ≤
        (D0.variation hd ε h / 18) ^ s.length)

theorem records_le (hvar : JetAt Q p x y hd ε h)
    (η : Ω L₀ p x) (g : D11.Context x) (s : Code d) (hs : s ≠ []) :
    mass y (D11.lookupRecords Q L₀ p x η Hh g s) ≤ D0.variation hd ε h ^ s.length := by
  classical
  simp only [D11.lookupRecords]
  split
  · rw [mass_nil]
    exact pow_nonneg (zero_le_one.trans (D0.variation_ge hd ε h)) _
  · rename_i w rs he
    obtain ⟨u,hu,hu'⟩ := List.mem_map.mp (List.mem_of_find?_eq_some he)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hu'
    have hl : x.P.live u := (Finset.mem_filter.mp (Finset.mem_toList.mp hu)).2
    refine (sum_designate Q L₀ p x y η Hh u g s _ (fun _ h => h)).trans ?_
    refine (mul_le_mul_of_nonneg_left (hvar η u hl (prio x Hh u g s) g s hs)
      (by positivity)).trans ?_
    rw [← mul_pow,mul_div_cancel₀ _ (by norm_num : (18:ℝ) ≠ 0)]

theorem menu_le (hvar : JetAt Q p x y hd ε h)
    (η : Ω L₀ p x) (g : D11.Context x) (b : Trial) (s : Code d) (hs : s ≠ []) :
    mass y (D11.menu Q L₀ p x η Hh g b s) ≤ D0.variation hd ε h ^ s.length := by
  have haux := (lookup_aux_le L₀ p x y η g b s hs).trans
    (pow_le_pow_left₀ (by norm_num) (variation_aux hd ε h) _)
  unfold D11.menu
  cases trialKind b
  · exact haux
  · exact haux
  · exact haux
  · exact records_le Q p x y Hh hd ε h hvar η g s hs

theorem op_le (η : Ω L₀ p x) (a : D12.Hd L₀ p x) (n : ℕ)
    (pre : Option x.V) (v : x.V) (ℓ : Letter d) (X : D12.Lab p x) (o : D12.Reports p x)
    (hvar : mark L₀ p x η Hh a n pre v ℓ X o = true → JetAt Q p x y hd ε h) :
    ‖op Q L₀ p x η Hh a y n pre v ℓ X o‖ ≤
      if mark L₀ p x η Hh a n pre v ℓ X o then 2 else 1 := by
  refine block_le (D12.W₀ L₀ p x a) n (D12.transition Q L₀ p x η Hh y n pre v ℓ X o) _
    (by split <;> norm_num) ?_ ?_
  · simp [D12.W₀,SC.Phi.wV,norm_unitRoot]
  refine local_le Q L₀ p x y η Hh n pre v ℓ X (D11.tableReports p x o)
    (D0.variation hd ε h) (D0.variation_ge hd ε h) ?_ ?_
  · change ‖(p.B : ℂ) * (D0.attenuation hd ε h p.B : ℂ)‖ * _ ≤ _
    rw [norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (D0.attenuation_bounds hd ε h p.B).1,mul_right_comm]
    exact D0.trial_norm hd ε h p.B
  · exact fun hm g b s hs _ => menu_le Q p x y Hh hd ε h (hvar hm) η g b s hs

theorem op_miss (η : Ω L₀ p x) (a : D12.Hd L₀ p x) (n : ℕ)
    (pre : Option x.V) (v : x.V) (ℓ : Letter d) (X : D12.Lab p x) (o : D12.Reports p x)
    (hm : mark L₀ p x η Hh a n pre v ℓ X o = false) :
    ‖op Q L₀ p x η Hh a y n pre v ℓ X o‖ ≤ 1 := by
  simpa only [hm,Bool.false_eq_true,↓reduceIte] using
    op_le Q p x y Hh hd ε h η a n pre v ℓ X o (by simp [hm])

theorem normQ_of_jetVariation (hx : OK (L₀).K ε p x)
    (hvar : ∀ y ∈ polyDisc ((L₀).K.ru p.B) ((L₀).K.rz p.B)
      ((L₀).K.rvv p.B) ((L₀).K.re p.B), JetAt Q p x y hd ε h) :
    FieldNormQ (kit Q L₀ p x).model (L₀).K.ru (L₀).K.rz (L₀).K.rvv (L₀).K.re (L₀).K.CQs
      p.Ccap x.n x.s := by
  refine ⟨u_le L₀ p x,v_le L₀ p x,?_,scale_le Q p x hd ε h hx,?_⟩
  · exact mul_nonneg (by norm_num : (0:ℝ) ≤ 5) (zero_le_one.trans (scale_one L₀ p x))
  intro η Hh a y hy n pre v ℓ X o
  exact op_le Q p x y Hh hd ε h η a n pre v ℓ X o (fun _ => hvar y hy)

/-! ## Cost zero, including correction-only components -/

private theorem sum_sublist {A : Type} {l r : List A} (hl : l.Sublist r)
    (f : A → ℝ) (hn : ∀ a, 0 ≤ f a) : (l.map f).sum ≤ (r.map f).sum := by
  induction hl with
  | slnil => exact le_rfl
  | cons a _ ih =>
    rw [List.map_cons,List.sum_cons]
    exact ih.trans (le_add_of_nonneg_left (hn a))
  | cons_cons a _ ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add le_rfl ih

private theorem ev_mono (a : A3) (k b e : ℕ) :
    ev y (RD12L.d7Mono a k b e) =
    y 0 ^ a.1 * y 1 ^ a.2.1 * y 2 ^ a.2.2 * y 3 ^ k * y 4 ^ b := by
  simp [ev,RD12L.d7Mono,SC.Phi.PhiIn.monoU,AH.N.rd5i_setE1_X]

private theorem jet_zero (ρ : Fin x.t → Fin m) (I : Part d x.t) (hi : 0 < I.cost)
    (hz : y 3 = 0) : ev y (jet Q L p x w ρ η I) = 0 := by
  simp only [jet]
  split
  · simp [map_sum,ev_mono,hz,zero_pow hi.ne']
  · exact map_zero _

private theorem sum_empty {A : Type} (l : List (List A)) (f : A → RPol)
    (hz : ∀ c ∈ l, ∀ i ∈ c, ev y (f i) = 0) :
    (l.map fun c => ‖ev y (c.map f).prod‖).sum = (l.countP List.isEmpty : ℝ) := by
  induction l with
  | nil => simp
  | cons c cs ih =>
    rw [List.map_cons,List.sum_cons,ih (fun a ha => hz a (List.mem_cons_of_mem _ ha))]
    cases c with
    | nil => simp [add_comm]
    | cons i c =>
      have hi := hz (i::c) (by simp) i (by simp)
      simp [hi]

private theorem matching_sublist (g : D11.Context x) (s : Code d) :
    ((D11.matching L p x w g s).map D11.Record.parts).Sublist (D8.placements L p x w) :=
  (parts_sublist L p x w g s).trans List.filter_sublist

theorem jetAt_zero (hx : OK (L₀).K ε p x) (hz : y 3 = 0) : JetAt Q p x y hd ε h := by
  intro η w hw ρ g s _
  have h₀ := missing_proof hd Q ε h p x hx
  have hp := paid_proof hd Q ε h p x hx h₀ (origin_proof hd Q ε h p x hx)
    (walls_proof hd Q ε h p x hx)
  obtain ⟨hcard,hmem⟩ := h₀ w (x.P.sdl_bareLive_of_live w hw)
  change (D8.placements L₀ p x w).countP List.isEmpty = 1 at hcard
  have hv := variation_aux hd ε h
  have hh := sum_sublist (matching_sublist L₀ p x w g s)
    (fun c => ‖ev y (c.map (jet Q L₀ p x w ρ η)).prod‖) (fun _ => norm_nonneg _)
  rw [List.map_map] at hh
  apply hh.trans
  rw [sum_empty y _ (jet Q L₀ p x w ρ η) ?_,hcard,Nat.cast_one]
  · exact one_le_pow₀ (by linarith)
  · intro c hc i hi
    exact jet_zero Q L₀ p x y η w ρ i (hp i (hmem c hc i hi)).1 hz

theorem op_zero (hx : OK (L₀).K ε p x) (hz : y 3 = 0)
    (η : Ω L₀ p x) (a : D12.Hd L₀ p x) (n : ℕ)
    (pre : Option x.V) (v : x.V) (ℓ : Letter d) (X : D12.Lab p x) (o : D12.Reports p x) :
    ‖op Q L₀ p x η Hh a y n pre v ℓ X o‖ ≤
      if mark L₀ p x η Hh a n pre v ℓ X o then 2 else 1 :=
  op_le Q p x y Hh hd ε h η a n pre v ℓ X o (fun _ => jetAt_zero Q p x y hd ε h hx hz)

/-! ## From local Taylor variation to the packet estimate

All the words behind one lookup share the reported sites. The realizing
word chosen by the table contributes a sublist of the original placements
on these sites. The restriction to nonempty placements leaves the one
empty occurrence for the independent correction estimate.
-/

private theorem required_card (u : x.V) (U V : Finset x.V) (l : D11.Names x)
    (bs : D5.Bits) (extra : x.V → D5.Bits) (s : Code d)
    (hs : D11.frame p x u U V l bs extra = some s) :
    U.card ≤ s.length+1 := by
  unfold D11.frame at hs
  obtain ⟨a,hw,he⟩ := Option.bind_eq_some_iff.mp hs
  have h := walk_spec p x u (U ∪ V ∪ (l.map Prod.fst).toFinset) a hw
  have hl : U ⊆ (AH.decode x.P u a).toFinset :=
    fun v hv => h (mem_union_left _ (mem_union_left _ hv))
  refine (card_le_card hl).trans ((List.toFinset_card_le _).trans
    ((AH.decode_length_le ..).trans (Nat.add_le_add_right ?_ 1)))
  have he' := Option.some.inj he
  simp only [D10.contour] at he'
  rw [← he',List.length_append]
  exact Nat.le_add_left _ _

private theorem required_subset (c : D11.Parts x) (F : D11.Signs L p x) :
    D11.required L p x w c ∅ ⊆ D11.required L p x w c F := by
  have hm : D11.margin L p x w c ∅ ⊆ D11.margin L p x w c F := by
    apply Finset.biUnion_subset_biUnion_of_subset_left
    exact union_subset_union (Subset.refl _)
      (Finset.biUnion_subset_biUnion_of_subset_left _ (empty_subset _))
  have hc : D11.claims L p x w c ∅ ⊆ D11.claims L p x w c F := by
    simp only [D11.claims]
    intro a ha
    simp only [List.mem_append,List.mem_map,Finset.mem_toList] at ha ⊢
    exact ha.imp_left (fun ⟨i,hi,e⟩ => ⟨i,hm hi,e⟩)
  have hf (f : D11.Claim x.V → List x.V) :
      ((D11.claims L p x w c ∅).flatMap f).toFinset ⊆
        ((D11.claims L p x w c F).flatMap f).toFinset := by
    intro a ha
    obtain ⟨b,hb,e⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp ha)
    exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨b,hc hb,e⟩)
  simp only [D11.required,D11.sites]
  refine union_subset_union (image_subset_image (union_subset_union (union_subset_union hm ?_)
      (Subset.refl _))) (hf _)
  intro a ha
  obtain ⟨b,hb,e⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp ha)
  exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨b,hc hb,e⟩)

private theorem local_sublist (g : D11.Context x) (s : Code d) :
    ∃ U : Finset x.V, U.card ≤ s.length + 1 ∧
      ((D11.matching L p x w g s).map D11.Record.parts).Sublist
        (localLists L p x w U s.length) := by
  classical
  by_cases he : D11.matching L p x w g s = []
  · exact ⟨∅,by simp,by simp [he]⟩
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ he
  have hr (r : D11.Record L p x) (h : r ∈ D11.matching L p x w g s) :
      D11.matchesReport L p x w g s r := of_decide_eq_true (List.mem_filter.mp h).2
  refine ⟨(D11.seen x g s).image Prod.fst,?_,?_⟩
  · rw [(hr a ha).2.2.1]
    have hm := (hr a ha).2.2.2.2
    simp only [D11.recordCode] at hm
    exact required_card p x _ _ _ _ _ _ _ hm
  · let f := fun c => decide (D8.zGrade c ≤ s.length ∧
      D11.required L p x w c ∅ ⊆ (D11.seen x g s).image Prod.fst)
    have hs := (parts_sublist L p x w g s).filter f
    have hf (c) (hc : c ∈ (D11.matching L p x w g s).map D11.Record.parts) : f c = true := by
      obtain ⟨r,h,rfl⟩ := List.mem_map.mp hc
      have hm := hr r h
      have hb := record_bound L p x w r s hm.2.2.2.2
      exact decide_eq_true ⟨by omega,by rw [hm.2.2.1]; exact required_subset L p x w _ _⟩
    rw [List.filter_eq_self.mpr hf] at hs
    exact hs

local notation "r₀" => D0.disc hd ε h p.B
local notation "V₀" => D0.variation hd ε h

/-- Local Taylor variation before the cost weight. No absolute values
are moved inside the scalar at a fixed Taylor order. -/
def taylorMass (ρ : Fin x.t → Fin m) (η : Ω L₀ p x) (I : Part d x.t) : ℝ :=
  ∑ b ∈ range (H p x + 1), ‖taylorCoef b (D8.scalar L₀ p x w η Q ρ I)‖ * r₀ ^ b

private theorem tm_nonneg (ρ : Fin x.t → Fin m) (η : Ω L₀ p x) (I : Part d x.t) :
    0 ≤ taylorMass Q p x w hd ε h ρ η I := by
  have := D0.disc_pos hd ε h p.B
  exact sum_nonneg fun _ _ => by positivity

private theorem ev_jet (ρ : Fin x.t → Fin m) (η : Ω L₀ p x)
    (hy : y ∈ polyDisc r₀ r₀ r₀ r₀) (I : Part d x.t) :
    ‖ev y (jet Q L₀ p x w ρ η I)‖ ≤ r₀ ^ I.cost * taylorMass Q p x w hd ε h ρ η I := by
  have hr := D0.disc_pos hd ε h p.B
  have ht : r₀ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hu (i : Fin 6) (hi : i.val < 3) (k : ℕ) : ‖y i‖ ^ k ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) ((hy.1 i hi).trans ht)
  simp only [jet]
  split
  · rw [map_sum,taylorMass,mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun b _ => ?_)
    rw [map_mul,ev_C,ev_mono]
    simp only [norm_mul,norm_pow]
    conv_rhs => rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine mul_le_mul ?_ (pow_le_pow_left₀ (norm_nonneg _) hy.2.2.1 _) (by positivity)
      (by positivity)
    refine (mul_le_of_le_one_left (by positivity) ?_).trans
      (pow_le_pow_left₀ (norm_nonneg _) hy.2.1 _)
    exact mul_le_one₀ (mul_le_one₀ (hu 0 (by decide) _) (by positivity) (hu 1 (by decide) _))
      (by positivity) (hu 2 (by decide) _)
  · rw [map_zero,norm_zero]
    exact mul_nonneg (by positivity) (tm_nonneg Q p x w hd ε h ρ η I)

private theorem tm_prod_nonneg (ρ : Fin x.t → Fin m) (η : Ω L₀ p x) (c : D11.Parts x) :
    0 ≤ (c.map (taylorMass Q p x w hd ε h ρ η)).prod := by
  induction c with
  | nil => simp
  | cons I c ih =>
    rw [List.map_cons,List.prod_cons]
    exact mul_nonneg (tm_nonneg Q p x w hd ε h ρ η I) ih

private theorem ev_list (ρ : Fin x.t → Fin m) (η : Ω L₀ p x)
    (hy : y ∈ polyDisc r₀ r₀ r₀ r₀) (c : D11.Parts x) :
    ‖ev y (c.map (jet Q L₀ p x w ρ η)).prod‖ ≤
      r₀ ^ D8.zGrade c * (c.map (taylorMass Q p x w hd ε h ρ η)).prod := by
  have hr := D0.disc_pos hd ε h p.B
  induction c with
  | nil => simp [D8.zGrade]
  | cons I c ih =>
    have hg : D8.zGrade (I :: c) = I.cost + D8.zGrade c := by simp [D8.zGrade]
    rw [List.map_cons,List.prod_cons,map_mul,norm_mul,hg,pow_add,List.map_cons,List.prod_cons,
      mul_mul_mul_comm]
    exact mul_le_mul (ev_jet Q p x y w hd ε h ρ η hy I) ih (norm_nonneg _)
      (mul_nonneg (by positivity) (tm_nonneg Q p x w hd ε h ρ η I))

/-- A sufficient R12 estimate on nonempty placements. The sum is over
occurrences, so it includes the multiplicity from replay and splitting.
It does not involve an operator, label, priority table or report. -/
def PositiveVariation : Prop :=
  ∀ (w : Word d x.t), x.P.live w →
  ∀ (ρ : Fin x.t → Fin m) (η : Ω L₀ p x) (U : Finset x.V) (q : ℕ), 1 ≤ q → U.card ≤ q+1 →
    (((localLists L₀ p x w U q).filter fun c => !c.isEmpty).map fun c =>
      (c.map (taylorMass Q p x w hd ε h ρ η)).prod / V₀ ^ D8.zGrade c).sum ≤ (V₀ / 18) ^ q

private theorem discount (k : ℕ) (hk : 1 ≤ k) :
    r₀ ^ k ≤ 1/16 * (1 / V₀ ^ k) := by
  have hv : 0 < V₀ := zero_lt_one.trans_le (D0.variation_ge hd ε h)
  have hr := D0.disc_pos hd ε h p.B
  have hdisc : r₀ * V₀ ≤ 1/16 := by
    refine (mul_le_mul_of_nonneg_right (min_le_left _ _) hv.le).trans ?_
    rw [D0.attenuation,div_mul_eq_mul_div,one_mul,div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_nonneg (Nat.cast_nonneg p.B : 0 ≤ (p.B:ℝ)) hv.le]
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),← mul_pow]
  exact (pow_le_pow_of_le_one (by positivity) (hdisc.trans (by norm_num)) hk).trans
    (by simpa using hdisc)

private theorem sum_nonempty {A : Type} (l : List (List A)) (f : List A → ℝ)
    (he : f [] = 1) :
    (l.map f).sum = l.countP List.isEmpty + ((l.filter fun c => !c.isEmpty).map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases a <;> simp [he,ih] <;> ring

private theorem grade_pos (hx : OK (L₀).K ε p x) (hw : x.P.live w) (c : D11.Parts x)
    (hc : c ∈ D8.placements L₀ p x w) (hne : c.isEmpty = false) : 1 ≤ D8.zGrade c := by
  have h₀ := missing_proof hd Q ε h p x hx
  have hp := paid_proof hd Q ε h p x hx h₀ (origin_proof hd Q ε h p x hx)
    (walls_proof hd Q ε h p x hx)
  cases c with
  | nil => contradiction
  | cons i l =>
    have hi := (h₀ w (x.P.sdl_bareLive_of_live w hw)).2 (i::l) hc i List.mem_cons_self
    exact (hp i hi).1.trans_le (by simp [D8.zGrade])

theorem jetAt_of_positive (hx : OK (L₀).K ε p x) (hpos : PositiveVariation Q p x hd ε h)
    (hy : y ∈ polyDisc r₀ r₀ r₀ r₀) : JetAt Q p x y hd ε h := by
  intro η w hw ρ g s hs
  have hq := List.length_pos_iff.mpr hs
  obtain ⟨U,hU,hsub⟩ := local_sublist L₀ p x w g s
  let l := localLists L₀ p x w U s.length
  let f := fun c : D11.Parts x => ‖ev y (c.map (jet Q L₀ p x w ρ η)).prod‖
  have h₁ := sum_sublist hsub f (fun _ => norm_nonneg _)
  rw [List.map_map] at h₁
  refine h₁.trans ?_
  change (l.map f).sum ≤ _
  rw [sum_nonempty l f (by simp [f])]
  have hmem : l.Sublist (D8.placements L₀ p x w) :=
    List.filter_sublist.trans List.filter_sublist
  have he : (l.countP List.isEmpty : ℝ) ≤ 1 := by
    have hc := (missing_proof hd Q ε h p x hx w (x.P.sdl_bareLive_of_live w hw)).1
    change (D8.placements L₀ p x w).countP List.isEmpty = 1 at hc
    exact_mod_cast hmem.countP_le.trans hc.le
  have hN := hpos w hw ρ η U s.length hq hU
  refine (add_le_add he (le_trans ?_ (mul_le_mul_of_nonneg_left hN
    (by norm_num : (0:ℝ) ≤ 1/16)))).trans ?_
  · rw [← List.sum_map_mul_left]
    refine List.sum_le_sum fun c hc => ?_
    obtain ⟨hcr,hne⟩ := List.mem_filter.mp hc
    have hk := grade_pos Q p x w hd ε h hx hw c (hmem.subset hcr) (by simpa using hne)
    refine (ev_list Q p x y w hd ε h ρ η hy c).trans ?_
    refine (mul_le_mul_of_nonneg_right (discount p hd ε h _ hk)
      (tm_prod_nonneg Q p x w hd ε h ρ η c)).trans ?_
    simp only [mul_assoc,div_eq_inv_mul,mul_one]
    exact le_rfl
  · have hv := variation_aux hd ε h
    have hv' : 2 ≤ (V₀ / 18) ^ s.length := by
      exact (show (2:ℝ) ≤ V₀ / 18 by linarith).trans
        ((pow_one _).ge.trans (pow_le_pow_right₀ (by linarith) hq))
    linarith

theorem normQ_of_positive (hx : OK (L₀).K ε p x)
    (hpos : PositiveVariation Q p x hd ε h) :
    FieldNormQ (kit Q L₀ p x).model (L₀).K.ru (L₀).K.rz (L₀).K.rvv (L₀).K.re (L₀).K.CQs
      p.Ccap x.n x.s :=
  normQ_of_jetVariation Q p x hd ε h hx (fun y => jetAt_of_positive Q p x y hd ε h hx hpos)

/-- Separating the two uniform estimates is sufficient. The first
counts actual occurrences of nonempty lists on the specified sites.
The second is a pointwise bound on the retained Taylor coefficients. -/
theorem positive_of_count_and_mass
    (hc : ∀ (w : Word d x.t), x.P.live w → ∀ U q, 1 ≤ q → U.card ≤ q+1 →
      (((localLists L₀ p x w U q).filter fun c => !c.isEmpty).length : ℝ) ≤ (V₀ / 18) ^ q)
    (hm : ∀ (w : Word d x.t), x.P.live w → ∀ ρ η, ∀ c ∈ recorded L₀ p x w, ∀ I ∈ c,
      taylorMass Q p x w hd ε h ρ η I ≤ V₀ ^ I.cost) :
    PositiveVariation Q p x hd ε h := by
  intro w hw ρ η U q hq hu
  have hv : 0 < V₀ := zero_lt_one.trans_le (D0.variation_ge hd ε h)
  have hprod (c : D11.Parts x)
      (hi : ∀ I ∈ c, taylorMass Q p x w hd ε h ρ η I ≤ V₀ ^ I.cost) :
      (c.map (taylorMass Q p x w hd ε h ρ η)).prod ≤ V₀ ^ D8.zGrade c := by
    induction c with
    | nil => simp [D8.zGrade]
    | cons I c ih =>
      have hg : D8.zGrade (I :: c) = I.cost + D8.zGrade c := by simp [D8.zGrade]
      rw [List.map_cons,List.prod_cons,hg,pow_add]
      exact mul_le_mul (hi _ List.mem_cons_self) (ih fun i h => hi i (List.mem_cons_of_mem _ h))
        (tm_prod_nonneg Q p x w hd ε h ρ η _) (by positivity)
  let cs := (localLists L₀ p x w U q).filter fun c => !c.isEmpty
  refine le_trans (b := (cs.map fun _ => (1:ℝ)).sum) ?_ ?_
  · refine List.sum_le_sum fun c hc' => ?_
    have hr : c ∈ recorded L₀ p x w := (List.mem_filter.mp (List.mem_filter.mp hc').1).1
    exact (div_le_one (by positivity)).mpr (hprod _ (hm w hw ρ η c hr))
  · simpa [cs] using hc w hw U q hq hu

private theorem tm_le (ρ : Fin x.t → Fin m) (η : Ω L₀ p x) (I : Part d x.t)
    (hb : ∀ b ≤ H p x, ‖taylorCoef b (D8.scalar L₀ p x w η Q ρ I)‖ ≤
      V₀ ^ I.cost / 2 * V₀ ^ b) :
    taylorMass Q p x w hd ε h ρ η I ≤ V₀ ^ I.cost := by
  have hv : 0 < V₀ := zero_lt_one.trans_le (D0.variation_ge hd ε h)
  have hr := D0.disc_pos hd ε h p.B
  have hdv : V₀ * r₀ ≤ 1/2 := by
    have h₁ := discount p hd ε h 1 le_rfl
    rw [pow_one,pow_one,← mul_div_assoc,mul_one,le_div_iff₀ hv] at h₁
    rw [mul_comm]
    exact h₁.trans (by norm_num)
  refine le_trans (b := V₀ ^ I.cost / 2 *
    ∑ b ∈ range (H p x + 1), (1 / (2 : ℝ)) ^ b) ?_ ?_
  · rw [taylorMass,mul_sum]
    refine sum_le_sum fun b h => ?_
    refine (mul_le_mul_of_nonneg_right (hb b (Nat.le_of_lt_succ (mem_range.mp h)))
      (by positivity : 0 ≤ r₀ ^ b)).trans ?_
    rw [mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hdv _) (by positivity)
  · exact (mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (by positivity)).trans
      (by rw [div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)])

/-- A version exposing the three local estimates separately. Neither
the size of the packet register nor the number of realizing words enters
the prices. The expansion to frame lists preserves repeated histories. -/
theorem normQ_of_frames (hx : OK (L₀).K ε p x) (B C : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hBC : B * C ≤ V₀ / 18)
    (hcount : ∀ (w : Word d x.t), x.P.live w → ∀ U q, 1 ≤ q → U.card ≤ q+1 →
      ((activeFrames L₀ p x w U q).length : ℝ) ≤ B ^ q)
    (harrows : ∀ (w : Word d x.t), x.P.live w → ∀ U q, 1 ≤ q → U.card ≤ q+1 →
      ∀ F ∈ activeFrames L₀ p x w U q, IncidencePrice L₀ x w F (C ^ q))
    (hscalar : ∀ (w : Word d x.t), x.P.live w → ∀ ρ η, ∀ c ∈ recorded L₀ p x w, ∀ I ∈ c,
      ∀ b ≤ H p x, ‖taylorCoef b (D8.scalar L₀ p x w η Q ρ I)‖ ≤ V₀ ^ I.cost / 2 * V₀ ^ b) :
    FieldNormQ (kit Q L₀ p x).model (L₀).K.ru (L₀).K.rz (L₀).K.rvv (L₀).K.re (L₀).K.CQs
      p.Ccap x.n x.s := by
  apply normQ_of_positive Q p x hd ε h hx
  apply positive_of_count_and_mass
  · intro w hw U q hq hu
    exact (count_of_frames L₀ p x w U q B C hC (hcount w hw U q hq hu)
      (harrows w hw U q hq hu)).trans (pow_le_pow_left₀ (mul_nonneg hB hC) hBC _)
  · intro w hw ρ η c hc I hi
    exact tm_le Q p x w hd ε h ρ η I (hscalar w hw ρ η c hc I hi)

/-- If the path exhausts the finite set, there are no realizing
words. The bound still concerns the matrices on every input report. -/
theorem normQ_long (hx : OK (L₀).K ε p x) (ht : x.P.S.card ≤ x.t) :
    FieldNormQ (kit Q L₀ p x).model (L₀).K.ru (L₀).K.rz (L₀).K.rvv (L₀).K.re (L₀).K.CQs
      p.Ccap x.n x.s := by
  apply normQ_of_jetVariation Q p x hd ε h hx
  intro y _ η w hw
  obtain ⟨st,hst⟩ := Option.isSome_iff_exists.mp hw
  have hi := x.P.run_inv w st hst
  have h₁ := Finset.card_pos.mpr ⟨_,hi.cur_mem⟩
  have h₂ := hi.card
  omega

theorem normQ_of_partPrice (hx : OK (L₀).K ε p x)
    (hc : ∀ (w : Word d x.t), x.P.live w → ∀ U q, 1 ≤ q → U.card ≤ q+1 →
      (((localLists L₀ p x w U q).filter fun c => !c.isEmpty).length : ℝ) ≤ (V₀ / 18) ^ q)
    (hm : ∀ (w : Word d x.t), x.P.live w → ∀ ρ η, ∀ c ∈ recorded L₀ p x w, ∀ I ∈ c,
      partPrice hd Q ε h p x w η ρ I ≤ V₀ ^ I.cost) :
    FieldNormQ (kit Q L₀ p x).model (L₀).K.ru (L₀).K.rz (L₀).K.rvv (L₀).K.re (L₀).K.CQs
      p.Ccap x.n x.s := by
  apply normQ_of_positive Q p x hd ε h hx
  apply positive_of_count_and_mass Q p x hd ε h hc
  intro w hw ρ η c hc I hi
  have h₀ := missing_proof hd Q ε h p x hx
  have hg := graded_proof hd Q ε h p x hx h₀ (origin_proof hd Q ε h p x hx)
    (walls_proof hd Q ε h p x hx)
  have hp := (h₀ w (x.P.sdl_bareLive_of_live w hw)).2 c (List.mem_filter.mp hc).1 I hi
  exact (scalar_mass hd Q ε h p x w η ρ I (hg I hp).1).trans (hm w hw ρ η c hc I hi)

theorem normQ_of_local (hx : OK (L₀).K ε p x) {B R C : ℝ}
    (hb : LocalBounds hd Q ε h p x B R C) :
    FieldNormQ (kit Q L₀ p x).model (L₀).K.ru (L₀).K.rz (L₀).K.rvv (L₀).K.re (L₀).K.CQs
      p.Ccap x.n x.s :=
  normQ_of_partPrice Q p x hd ε h hx
    (fun w => count_of_local hd Q ε h p x w hx hb)
    (fun w => part_of_local hd Q ε h p x w hx hb)

theorem normQ_of_budget (hx : OK (L₀).K ε p x)
    (hb : SourceCount.Configurations p x hd Q ε h) (hr : Budget.Tables hd Q ε h p x)
    (hc : Budget.Rows hd Q ε h p x) :
    FieldNormQ (make hd Q ε h p x).kit.model (L₀).K.ru (L₀).K.rz (L₀).K.rvv
      (L₀).K.re (L₀).K.CQs p.Ccap x.n x.s :=
  normQ_of_local Q p x hd ε h hx (Budget.local_bounds hd Q ε h p x
    (Menu.histories p x hd Q ε h hx.1 (SourceCount.initial p x hd Q ε h hx.1 hb)) hr hc)

/-- `Budget.Tables` is proved in CA1V2_P25_Tables.lean (`Tab.tables_proof`).
The source count and the row budgets remain. -/
theorem normQ_of_counts (hx : OK (L₀).K ε p x)
    (hb : SourceCount.Configurations p x hd Q ε h) (hc : Budget.Rows hd Q ε h p x) :
    FieldNormQ (make hd Q ε h p x).kit.model (L₀).K.ru (L₀).K.rz (L₀).K.rvv
      (L₀).K.re (L₀).K.CQs p.Ccap x.n x.s :=
  normQ_of_budget Q p x hd ε h hx hb (Tab.tables_proof hd Q ε h p x hx.1) hc

end P25
end CritFPTAS.CA1V2J
end
