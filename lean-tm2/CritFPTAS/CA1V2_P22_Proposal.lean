import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_D13
import CritFPTAS.CA1V2_P20
import CritFPTAS.ahm2bN_rd5_identity

/-!
# CA-1 v2, P22. Integrating the request labels

The default consumes no letters even on a hit. In a selected branch
the single price of the simultaneous string cancels against the single
gain of D11.shift, including all separators (packets.md:15–31).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22
open Finset AH AH.N ReadoutAsm CA2 SC.Phi D11
open D10 (Trial Code)
set_option maxHeartbeats 220000
set_option maxRecDepth 4096

variable {d m : ℕ}

section Columns
variable {S A : Type} (π : RPol →ₐ[ℂ] RPol)

/-- Test a sparse column against an arbitrary continuation. The inner
fold uses e = 1. The outer fold acts on already specialized columns. -/
def test (f : S → RPol) (xs : List (S × RPol)) : RPol :=
  (xs.map fun y => π y.2 * f y.1).sum

private theorem test_add (f g : S → RPol) (xs : List (S × RPol)) :
    test π (fun s => f s + g s) xs = test π f xs + test π g xs := by
  induction xs with
  | nil => simp [test]
  | cons y ys ih =>
    simp only [test, List.map_cons, List.sum_cons, mul_add] at ih ⊢
    rw [ih, add_add_add_comm]

private theorem test_summation [Fintype A] (w : A → RPol) (f : A → S → RPol)
    (xs : List (S × RPol)) :
    (∑ a, w a * test π (f a) xs) = test π (fun s => ∑ a, w a * f a s) xs := by
  induction xs with
  | nil => simp [test]
  | cons y ys ih =>
    simp only [test,List.map_cons,List.sum_cons,mul_add,sum_add_distrib] at ih ⊢
    rw [ih, Finset.mul_sum]
    refine congrArg₂ (fun a b : RPol => a + b) ?_ rfl
    exact sum_congr rfl fun a _ => mul_left_comm _ _ _

def extendCol (t : S → List (S × RPol)) (xs : List (S × RPol)) :=
  xs.flatMap fun y => (t y.1).map fun z => (z.1,y.2*z.2)

theorem test_extend (f : S → RPol) (t : S → List (S × RPol)) (xs : List (S × RPol)) :
    test π f (extendCol t xs) = test π (fun s => test π f (t s)) xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [test,extendCol,List.flatMap_cons,List.map_append,List.sum_append,
      List.map_cons,List.sum_cons,List.map_map,Function.comp_def,map_mul,mul_assoc] at ih ⊢
    rw [ih, List.sum_map_mul_left]

/-- An independent choice at each index can be integrated inside the
fold. No nonzero-weight or injectivity hypothesis on the columns. -/
theorem mean_forward [Fintype A] (w : A → RPol) {n : ℕ}
    (T : Fin n → A → S → List (S × RPol)) (xs : List (S × RPol)) (f : S → RPol) :
    (∑ X : Fin n → A, (∏ i, w (X i)) *
      test π f ((List.finRange n).foldl (fun ys i => extendCol (T i (X i)) ys) xs)) =
    test π ((List.finRange n).foldr
      (fun i g s => ∑ a, w a * test π g (T i a s)) f) xs := by
  induction n generalizing xs with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ : Fin (n+1) => A).sum_comp, Fintype.sum_prod_type,
      List.finRange_succ]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      List.foldl_cons, List.foldl_map, List.foldr_cons, List.foldr_map, mul_assoc, ← mul_sum]
    rw [← test_summation]
    refine sum_congr rfl fun a _ => ?_
    rw [ih (fun i => T i.succ) (extendCol (T 0 a) xs), test_extend]

theorem mean_reverse [Fintype A] (w : A → RPol) {n : ℕ}
    (T : Fin n → A → S → List (S × RPol)) (xs : List (S × RPol)) (f : S → RPol) :
    (∑ X : Fin n → A, (∏ i, w (X i)) *
      test π f ((List.finRange n).reverse.foldl (fun ys i => extendCol (T i (X i)) ys) xs)) =
    test π ((List.finRange n).reverse.foldr
      (fun i g s => ∑ a, w a * test π g (T i a s)) f) xs := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ : Fin (n+1) => A).sum_comp, Fintype.sum_prod_type,
      List.finRange_succ]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      List.reverse_cons, ← List.map_reverse, List.foldl_append, List.foldl_map,
      List.foldr_append, List.foldr_map, List.foldl_cons, List.foldl_nil, List.foldr_cons,
      List.foldr_nil, mul_assoc, test_extend]
    rw [sum_comm]
    simp_rw [mul_left_comm (w _) (∏ i : Fin n, _), ← mul_sum, test_summation]
    exact ih (fun i => T i.succ) _

end Columns

variable (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)
  (w : Word d x.t) (ρ : Fin x.t → Fin m) (η : Ω L p x)
abbrev Label (p : Par) (x : Instc d) := ReqLab (cutL p.CQ x.n x.s) d

def price (a : Label p x) : RPol := MvPolynomial.C ((reqLabLaw d p.B _ a : ℝ) : ℂ)

theorem price_one : ∑ a : Label p x, price p x a = 1 := by
  simp only [price, ← map_sum, ← Complex.ofReal_sum, ← Rat.cast_sum, reqLabLaw_sum,
    Rat.cast_one, Complex.ofReal_one, map_one]

private theorem price_selected (hB : 2 * (d + 2) ≤ p.B) (a : Label p x)
    (ha : 0 < a.1.val) :
    price p x a * MvPolynomial.C ((p.B : ℂ)^a.1.val) = 1 := by
  rw [price, reqLabLaw_eq hB _ a ha, ← map_mul]
  have hp : 0 < p.B := by omega
  push_cast
  have hn : (p.B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [one_div, inv_mul_cancel₀ (pow_ne_zero a.1.val hn), map_one]

variable (h : Priorities x m) (g : Context x) (b : Trial) (z : State L p x)

private theorem no_empty :
    selected Q L p x η h g b [] = [] := by
  simp [selected,hit,firstPiece]

/-- Unweighted shift at a fixed spelling length; using D11.shift itself
preserves the private cap and the simultaneous register conflicts. -/
def plain (b : Trial) (v : x.V) (q : ℕ) (z : State L p x) (r : Act L p x) :=
  shift L p x (p.B : ℂ)⁻¹ (trialKind b) v q z r

private theorem cancel_shift (hB : 2 * (d + 2) ≤ p.B) (a : Label p x) (ha : 0 < a.1.val)
    (r : Act L p x) (f : State L p x → RPol) :
    price p x a * test AH.setE1 f (shift L p x 1 (trialKind b) g.site a.1.val z r).toList =
      test AH.setE1 f (plain L p x b g.site a.1.val z r).toList := by
  have hp : (p.B : ℂ) ≠ 0 := by exact_mod_cast (show p.B ≠ 0 by omega)
  unfold plain shift
  by_cases hc : z.1.val + a.1.val ≤ depth L p x
  · cases applyAction L p x (trialKind b) g.site r z.2 with
    | none => simp [hc,test]
    | some t =>
      have hgain := price_selected p x hB a ha
      rw [map_pow, map_natCast] at hgain
      simp [hc,test,hp, ← mul_assoc, hgain]
  · simp [hc,test]

private theorem cancel_selection (hB : 2 * (d + 2) ≤ p.B) (a : Label p x)
    (f : State L p x → RPol) :
    let s := List.ofFn a.2
    let acts := selected Q L p x η h g b s
    price p x a * test AH.setE1 f (acts.filterMap (shift L p x 1 (trialKind b) g.site s.length z)) =
      test AH.setE1 f (acts.filterMap (plain L p x b g.site s.length z)) := by
  dsimp only
  rw [List.length_ofFn]
  by_cases ha : 0 < a.1.val
  · generalize selected Q L p x η h g b (List.ofFn a.2) = acts
    induction acts with
    | nil => simp [test]
    | cons r rs ih =>
      have he := cancel_shift L p x g b z hB a ha r f
      have hcons {A B : Type} (u : A → Option B) (y : A) (ys : List A) :
          (y :: ys).filterMap u = (u y).toList ++ ys.filterMap u := by
        cases hy : u y <;> simp [hy]
      rw [hcons,hcons]
      simp only [test,List.map_append,List.sum_append,mul_add] at he ih ⊢
      rw [he,ih]
  · have he : List.ofFn a.2 = [] := List.length_eq_zero_iff.mp (by rw [List.length_ofFn]; omega)
    simp [he,no_empty,test]

/-- The default has total mass one. It does not lose the mass of
selected labels, since D11.trial includes it on each such label too. -/
theorem mean_trial (hB : 2 * (d + 2) ≤ p.B) (G : Label p x → Context x)
    (site : x.V) (hg : ∀ a, (G a).site = site) (f : State L p x → RPol) :
    (∑ a : Label p x, price p x a *
      test AH.setE1 f (trial Q L p x η 1 h (G a) b (List.ofFn a.2) z)) =
    test AH.setE1 f (shift L p x 1 (trialKind b) site 0 z ⟨[],1⟩).toList +
    ∑ a : Label p x, test AH.setE1 f
      ((selected Q L p x η h (G a) b (List.ofFn a.2)).filterMap
        (plain L p x b site a.1.val z)) := by
  have splitTest (s t : Column L p x) :
      test AH.setE1 f (s ++ t) = test AH.setE1 f s + test AH.setE1 f t := by
    simp [test]
  simp only [trial,splitTest,mul_add,sum_add_distrib,hg,List.length_ofFn,← sum_mul,
    price_one,one_mul]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  simpa only [hg,List.length_ofFn] using cancel_selection Q L p x η h (G a) b z hB a f

section Outer

def terminal (u : Tape) : RPol := if u.isEmpty then 1 else 0

theorem terminal_test (xs : List (Tape × RPol)) :
    test (AlgHom.id ℂ RPol) terminal xs =
      ((xs.filter fun b => b.1.isEmpty).map Prod.snd).sum := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [test,terminal,List.map_cons,List.sum_cons,List.filter_cons] at ih ⊢
    rw [ih]
    cases y.1.isEmpty <;> simp

def stamp (X : Letters p x) : RPol := ∏ b, price p x (X b)

theorem stamp_prod (X : Labels d x.t (cutL p.CQ x.n x.s)) :
    (∏ j, stamp p x (X j)) = MvPolynomial.C (CA2.mass p.B X) := by
  simp only [stamp,price,CA2.mass,Complex.ofReal_prod,map_prod]

def departure (j : Fin x.t) (f : Tape → RPol) (t : Tape) : RPol :=
  ∑ X : Letters p x, stamp p x X * test (AlgHom.id ℂ RPol) f (updates Q L p x w ρ η j X t)

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (he : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => plan hd Q ε he

/-- The actual private depth fits a single public proposal, with both
ceiling operations (CA1V2JTests.lean:1337). -/
theorem fits_depth (hx : OK (L₀).K ε p x) :
    depth L₀ p x ≤ cutL p.CQ x.n x.s :=
  (CA2.fits (A := (L₀).charge) hx le_rfl).1

/-- The two P20 identities concern the same restored entry. -/
theorem restored_zero (hx : OK (L₀).K ε p x)
    (w : Word d x.t) (ρ : Fin x.t → Fin m) (η : Ω L₀ p x) :
    rd5i_E0 (1 + avg p.B (delta Q L₀ p x w ρ η)) :=
  rd5i_E0_add rd5i_E0_one (avg0 (degree_proof hd Q ε he p x hx w ρ η))

theorem mean_product (hx : OK (L₀).K ε p x)
    (w : Word d x.t) (hw : x.P.live w) (ρ : Fin x.t → Fin m) (η : Ω L₀ p x) :
    1 + avg p.B (delta Q L₀ p x w ρ η) =
      (List.finRange x.t).reverse.foldr (departure Q L₀ p x w ρ η) terminal [] := by
  have h1 :
      1 + avg p.B (delta Q L₀ p x w ρ η) =
        ∑ X, CA2.mass p.B X • (1 + delta Q L₀ p x w ρ η X) := by
    simp only [avg,smul_add,sum_add_distrib,← sum_smul,mass_one,one_smul]
  rw [h1]
  have h2 := mean_reverse (AlgHom.id ℂ RPol) (stamp p x) (updates Q L₀ p x w ρ η)
    [([],1)] terminal
  refine Eq.trans ?_ (h2.trans ?_)
  · apply sum_congr rfl
    intro X _
    rw [MvPolynomial.smul_eq_C_mul, stamp_prod, terminal_test,
      product_proof hd Q ε he p x hx w hw ρ η X]
    rfl
  · simp only [test,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,map_one,one_mul]
    rfl

end Outer

section Inner

/-- Within a departure only the past report changes as the label
varies. This includes the patched report at the terminal site. -/
def frame (j : Fin x.t) (b : Trial) :
    Option (x.V × (Label p x → Context x)) :=
  let k := AH.depKey x.P w j
  let o := fun a => replayReports p x w j (fun _ => a) b
  if b.val < 4 then some (k.1,fun a => ⟨j.rev.val,k.1,k.2.1,some (w j),o a⟩)
  else if j.rev.val + 1 = x.t then
    (AH.dummyTarget x.P k.2.1 k.1 (w j)).map fun v =>
      (v,fun a => ⟨x.t,v,some k.1,none,AH.patchReport k.2.1 k.1 (w j) (o a)⟩)
  else none

variable (j : Fin x.t)

private lemma frame_site {v : x.V} {G : Label p x → Context x}
    (hf : frame p x w j b = some (v,G)) : ∀ a, (G a).site = v := by
  simp only [frame] at hf
  split at hf
  · cases hf; exact fun _ => rfl
  · split at hf
    · cases ho : AH.dummyTarget x.P (AH.depKey x.P w j).2.1 (AH.depKey x.P w j).1 (w j) <;>
        rw [ho] at hf <;> cases hf
      exact fun _ => rfl
    · cases hf

private lemma frame_context (X : Letters p x) :
    context x j.rev.val (AH.depKey x.P w j).2.1 (AH.depKey x.P w j).1 (w j)
      (replayReports p x w j X) b =
      (frame p x w j b).map (fun t => t.2 (X b)) := by
  simp only [context,frame]
  split
  · rfl
  · split
    · cases AH.dummyTarget x.P (AH.depKey x.P w j).2.1 (AH.depKey x.P w j).1 (w j) <;> rfl
    · rfl

def single (b : Trial) (a : Label p x) (z : State L p x) : Column L p x :=
  match frame p x w j b with
  | none => [(z,1)]
  | some t => trial Q L p x η 1 (byKey x w ρ j) (t.2 a) b (List.ofFn a.2) z

private theorem extend_id (xs : Column L p x) :
    extendCol (fun y => [(y,1)]) xs = xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih => simp [extendCol] at ih ⊢

private theorem block_eq (X : Letters p x) :
    block Q L p x η 1 (byKey x w ρ j) j.rev.val (AH.depKey x.P w j).2.1
      (AH.depKey x.P w j).1 (w j) X (replayReports p x w j X) =
    fun ys b => extendCol (single Q L p x w ρ η j b (X b)) ys := by
  funext ys b
  unfold single
  simp only [block,frame_context]
  cases frame p x w j b with
  | none => exact (extend_id L p x ys).symm
  | some _ => rfl

/-- No inverse probabilities remain. Each active trial has one
default followed by all selected actions from the matching reports. -/
def choices (b : Trial) (f : State L p x → RPol) (z : State L p x) : RPol :=
  match frame p x w j b with
  | none => f z
  | some (v,G) =>
    test AH.setE1 f (shift L p x 1 (trialKind b) v 0 z ⟨[],1⟩).toList +
    ∑ a : Label p x, test AH.setE1 f
      ((selected Q L p x η (byKey x w ρ j) (G a) b (List.ofFn a.2)).filterMap
        (plain L p x b v a.1.val z))

private theorem choices_eq (hB : 2 * (d + 2) ≤ p.B) :
    (fun b f z => ∑ a : Label p x, price p x a *
        test AH.setE1 f (single Q L p x w ρ η j b a z)) =
      choices Q L p x w ρ η j := by
  funext b f z
  simp only [choices,single]
  cases hf : frame p x w j b with
  | none => simp only [test,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      add_zero,map_one,one_mul,← sum_mul,price_one]
  | some t =>
    obtain ⟨v,G⟩ := t
    exact mean_trial Q L p x η (byKey x w ρ j) b z hB G v (frame_site p x w b j hf) f

def rawFold (f : Tape → RPol) (z : State L p x) : RPol :=
  (List.finRange (4+4)).foldr (choices Q L p x w ρ η j)
    (fun y => f (project L p x j y)) z

theorem mean_departure (hB : 2 * (d + 2) ≤ p.B) (f : Tape → RPol) (t : Tape) :
    departure Q L p x w ρ η j f t =
      ((D11.decode L p x t).map (rawFold Q L p x w ρ η j f)).getD 0 := by
  unfold departure updates
  cases D11.decode L p x t with
  | none => simp [test]
  | some y =>
    have h := mean_forward AH.setE1 (price p x) (single Q L p x w ρ η j)
      [(y,1)] (fun z => f (project L p x j z))
    rw [choices_eq Q L p x w ρ η j hB] at h
    refine Eq.trans ?_ (h.trans ?_)
    · apply sum_congr rfl
      intro X _
      unfold D11.replay D11.localStep stamp
      simp only [block_eq,Option.toList_some,List.flatMap_cons,List.flatMap_nil,
        List.append_nil,test,List.map_map,Function.comp_def,AlgHom.id_apply]
    · simp [test,rawFold]

def unpriced (j : Fin x.t) (f : Tape → RPol) (t : Tape) : RPol :=
  ((D11.decode L p x t).map (rawFold Q L p x w ρ η j f)).getD 0

end Inner

section Plan
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (he : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => plan hd Q ε he

theorem proposal (hx : OK (L₀).K ε p x)
    (w : Word d x.t) (hw : x.P.live w) (ρ : Fin x.t → Fin m) (η : Ω L₀ p x) :
    1 + avg p.B (delta Q L₀ p x w ρ η) =
      (List.finRange x.t).reverse.foldr (unpriced Q L₀ p x w ρ η) terminal [] := by
  have hB : 2 * (d + 2) ≤ p.B := hx.2.2.2.2.1.2.2.2.2.1
  have hu : departure Q L₀ p x w ρ η = unpriced Q L₀ p x w ρ η := by
    funext j f t
    exact mean_departure Q L₀ p x w ρ η j hB f t
  rw [mean_product hd Q ε he p x hx w hw, hu]

end Plan

end CritFPTAS.CA1V2J.P22
end
