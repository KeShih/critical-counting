import CritFPTAS.MilestoneAAssembly
import CritFPTAS.ConcreteCA1L_KBDC
import CritFPTAS.d6phi4Defs
import CritFPTAS.J4Defs
import CritFPTAS.ConcreteCA1Defs
import CritFPTAS.ShortShared4AH
import CritFPTAS.RD13LFinal
import CritFPTAS.ConcreteDDefs
import CritFPTAS.SCCutsPivotN_cut_piv
import CritFPTAS.SCLevelsBasic
import CritFPTAS.d6phi2N_muPhi2_isProb
import CritFPTAS.ShortShared4
import CritFPTAS.AlgTSpec
import CritFPTAS.MSATabFinal
import CritFPTAS.ConcreteD4D7Defs
import CritFPTAS.SCProbDV
import CritFPTAS.Probe2A5Bare
import CritFPTAS.SCClkSibRestUncond
import CritFPTAS.KIDFinal

-- B/Spine.lean
noncomputable section
namespace CritFPTAS.Adv
open Probe2Layout Probe2Layout.PTree SC.Proj SC.Phi.K4 ConcreteCA1.L Real
set_option maxHeartbeats 1500000

def comb (h : ℕ) : ℕ → PTree 1
  | 0 => full h
  | n+1 => node (fun i => if i = 0 then comb h n else full h)
def J : ℕ → Fin (1+1) := fun _ => 0
def zero : Pos 1 → Bool := fun _ => false

lemma deep (h n : ℕ) : h ≤ (comb h n).mn := by
  induction n with
  | zero => simp [comb, mn_full]
  | succ n ih =>
    rw [comb]
    refine le_trans (by omega : h ≤ 1 + h) (le_mn_node fun i => ?_)
    split_ifs
    · exact ih
    · exact (mn_full _).ge

lemma cp (k : ℕ) : chainPath J (k+1) = 0 :: chainPath J k := by
  unfold chainPath J
  simp [List.replicate_succ]
lemma along (h : ℕ) : ∀ k n : ℕ, k ≤ n →
    sub (comb h n) (chainPath J k) = some (comb h (n-k))
  | 0, n, _ => by simp [chainPath, sub]
  | k+1, n+1, hk => by simp [cp, comb, sub, along h k n (by omega)]

lemma laN (n : ℕ) : la 1 (lamK 0 (n+5) 0) = n := by
  have he : lamK 0 (n+5) 0 - 1 = (n : ℝ) := by unfold lamK; push_cast; ring
  simp [la, he]
lemma caseC {h n b : ℕ} (hh : b+3 ≤ h) (hn : 0 < n) :
    k4case2 1 b 0 0 (n+5) (comb h n) J (fun p => zero p = true) = .c := by
  have hx : ¬ ((∃ k ≤ n, notRegAt 1 b (comb h n) J k) ∨
      ∃ k ≤ n, exitsAt (comb h n) J k) := by
    rintro (⟨k,hk,hbad⟩|⟨k,hk,hbad⟩)
    · simp only [notRegAt,mul_one,along h k n hk] at hbad
      have := deep h (n-k)
      omega
    · simp only [exitsAt,along h k n hk, Option.some.injEq,reduceCtorEq, or_false] at hbad
      have he := deep h (n-k)
      rw [hbad] at he
      change h ≤ 0 at he
      omega
  simp [k4case2, laN, hn.ne', hx, zero]
lemma nochange (b : ℕ) (T : PTree 1) : actT b T zero zero = T := by
  have hs : shortAt b T zero = T := by
    induction T with
    | leaf => rfl
    | node c ih => unfold zero at *; simp [shortAt, ih]
  have hp : promAt T zero = T := by
    clear hs
    induction T with
    | leaf => rfl
    | node c ih => unfold zero at *; simp [promAt, ih]
  rw [actT, hs, hp]

def side (h : ℕ) := Bridge.val (full h : PTree 1) (fun _ => 0)
def F (a x : ℝ) := a * (1 - x) / (1 + a * (1 - x))
def it (a x : ℝ) : ℕ → ℝ
  | 0 => x
  | n+1 => F a (it a x n)
lemma nodeV (c : Fin 2 → PTree 1) (σ : Pos 1 → ℝ) :
    Bridge.val (node c) σ =
      F (4*(1-Bridge.val (c 1) (fun x => σ (1::x)))) (Bridge.val (c 0) (fun x => σ (0::x))) := by
  rw [Bridge.val]
  have prod2 (f : Fin (1+1) → ℝ) : ∏ i, f i = f 0 * f 1 := Fin.prod_univ_two f
  norm_num [SCAng.fwdV, prod2, F, lamc]
  <;> ring
lemma sideS (h : ℕ) : side (h+1) = F (4*(1-side h)) (side h) := by
  unfold side
  rw [full,nodeV]
lemma low (k : ℕ) : 0 ≤ side (2*k) ∧ side (2*k) < 1/2 := by
  induction k with
  | zero => norm_num [side,full,Bridge.val]
  | succ k ih =>
    rw [Nat.mul_succ,sideS,sideS]
    let s := side (2*k)
    let x := F (4*(1-s)) s
    have hs : 0 < 1 - s := by unfold s; linarith
    have hx : 1/2 < x := by
      unfold x F
      rw [lt_div_iff₀ (by positivity)]
      unfold s
      nlinarith [sq_nonneg (1/2 - side (2*k))]
    have hx' : 0 < 1-x := by
      unfold x F
      rw [sub_pos, div_lt_iff₀ (by positivity)]
      linarith
    change 0 ≤ F (4*(1-x)) x ∧ F (4*(1-x)) x < 1/2
    unfold F
    exact ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr (by nlinarith)⟩

lemma actual (h n : ℕ) :
    Bridge.val (comb h n) (fun _ => 0) = it (4*(1-side h)) (side h) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [comb, nodeV, it]; simp only [show (1 : Fin (1+1)) ≠ 0 by decide, if_false, if_true, ih]; rfl
lemma hat (h n : ℕ) :
    Bridge.val (cutAt (comb h n) (chainPath J n))
      (fun δ => if δ = chainPath J n then (1/2:ℝ) else 0) = it (4*(1-side h)) (1/2) n := by
  induction n with
  | zero => simp [chainPath,cutAt,Bridge.val,it]
  | succ n ih =>
    rw [cp,comb,cutAt,nodeV,it]
    simp only [show (1 : Fin (1+1)) ≠ 0 by decide, if_false, if_true, List.cons.injEq, false_and, true_and, ih]
    rfl

lemma spine_bound {b h : ℕ} {ε : ℝ} (he : 0 < ε) (hb : bblkT 2 ε ≤ b) (hh : b+3 ≤ h) :
    ∃ M : ℝ, ∀ n : ℕ, 0 < n →
      |it (4*(1-side h)) (side h) n - it (4*(1-side h)) (1/2) n| ≤
        M * (Real.exp (ε/4) / 2)^n := by
  obtain ⟨C,_,hc⟩ := blocks_spec_chain (d := 2) (by decide) he
  refine ⟨C / Real.sqrt b,fun n hn => ?_⟩
  have hl := hc b hb 1 0 le_rfl 0 (n+5) (comb h n) zero (by simp [StopOK,zero])
    zero J zero (caseC hh hn)
  have hd : dpow 1 (alphaK5T 2 ε * (n : ℝ)) = (Real.exp (ε/4)/2)^n := by
    have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hh' : Real.exp (ε/4)/2 = Real.exp (ε/4 - Real.log 2) := by
      rw [Real.exp_sub, Real.exp_log (by norm_num : (0:ℝ)<2)]
    unfold dpow alphaK5T
    rw [hh', ← Real.exp_nat_mul, Real.rpow_def_of_pos (by positivity)]
    norm_num
    congr 1
    field_simp
    <;> ring
  change |tv (actT b (comb h n) zero zero) zero [] -
      tvO (actT b (comb h n) zero zero) zero (k4a 1 0 0 (n+5) J) (pN 1) []| ≤
      C / Real.sqrt b * dpow 1 (alphaK5T 2 ε * (la 1 (lamK 0 (n+5) 0) : ℝ)) at hl
  rw [nochange, k4a, laN, hd] at hl
  have pp : pN 1 = 1/2 := by norm_num [pN]
  rw [pp] at hl
  rw [← actual, ← hat]
  simpa [tv, tvO, Bridge.occ, sub, sp, bv, zero] using hl

#print axioms spine_bound
lemma fixed {a : ℝ} (ha : 2 < a) : ∃ r : ℝ, 1/2 < r ∧ r < 1 ∧ a*(1-r)^2 = r := by
  let f := fun x : ℝ => a*(1-x)^2 - x
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc' (by norm_num : (1:ℝ)/2 ≤ 1) hf.continuousOn
    (show (0:ℝ) ∈ Set.Icc (f 1) (f (1/2)) from ⟨by simp [f],by unfold f; linarith⟩)
  unfold f at he
  obtain ⟨h1,h2⟩ := hr
  refine ⟨r,lt_of_le_of_ne h1 ?_, lt_of_le_of_ne h2 ?_, by linarith⟩
  · intro h
    rw [← h] at he
    linarith
  · intro h
    rw [h] at he
    linarith

def distR (r x y : ℝ) := |x-y|/((1-r*x)*(1-r*y))
lemma maps {a x : ℝ} (ha : 0 < a) (hx : x ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    it a x n ∈ Set.Icc (0:ℝ) 1 := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    have hi := sub_nonneg.mpr ih.2
    rw [it,F]
    exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith)⟩
lemma cross {a r x y : ℝ} (ha : 0 < a) (hr : 0 < r) (hr1 : r < 1) (he : a*(1-r)^2 = r)
    (hx : x ≤ 1) (hy : y ≤ 1) :
    distR r (F a x) (F a y) = r * distR r x y := by
  have heq (u : ℝ) (hu : u ≤ 1) : 1-r*F a u = (1-r*u)/((1-r)*(1+a*(1-u))) := by
    have hd : 0 < 1+a*(1-u) := by have := sub_nonneg.mpr hu; positivity
    have hp := sub_pos.mpr hr1
    unfold F
    field_simp
    <;> linear_combination (1-u)*he
  have dx : 0 < 1+a*(1-x) := by have := sub_nonneg.mpr hx; positivity
  have dy : 0 < 1+a*(1-y) := by have := sub_nonneg.mpr hy; positivity
  have diff : F a x - F a y = a*(y-x)/((1+a*(1-x))*(1+a*(1-y))) := by
    unfold F
    field_simp
    <;> ring
  unfold distR
  rw [heq x hx, heq y hy, diff, abs_div, abs_mul, abs_of_pos ha, abs_sub_comm y x,
    abs_of_pos (mul_pos dx dy)]
  have hrx : 0 < 1-r*x := by nlinarith
  have hry : 0 < 1-r*y := by nlinarith
  have hp := sub_pos.mpr hr1
  conv_rhs => lhs; rw [← he]
  field_simp
  <;> ring

lemma lower {a r x y : ℝ} (ha : 0 < a) (hr : 0 < r) (hr1 : r < 1) (he : a*(1-r)^2 = r)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    r^n * distR r x y * (1-r)^2 ≤ |it a x n - it a y n| := by
  have hn : distR r (it a x n) (it a y n) = r^n * distR r x y := by
    induction n with
    | zero => simp [it]
    | succ n ih =>
      rw [it,it,cross ha hr hr1 he (maps ha hx n).2 (maps ha hy n).2, ih, pow_succ]
      ring
  rw [← hn]
  have px : 1-r ≤ 1-r*it a x n := by nlinarith [(maps ha hx n).2]
  have py : 1-r ≤ 1-r*it a y n := by nlinarith [(maps ha hy n).2]
  have hp := sub_pos.mpr hr1
  have hd := mul_pos (hp.trans_le px) (hp.trans_le py)
  unfold distR
  rw [div_mul_eq_mul_div,div_le_iff₀ hd, sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul px py hp.le (hp.trans_le px).le) (abs_nonneg _)

theorem unbounded (b : ℕ) : ∃ ε : ℝ, 0 < ε ∧ b < RThrT 2 ε := by
  let h := 2*(b+3)
  obtain ⟨s, hside⟩ : ∃ s : ℝ, side h = s := ⟨_, rfl⟩
  let a := 4*(1-s)
  have hs : 0 ≤ s ∧ s < 1/2 := hside ▸ (show 0 ≤ side h ∧ side h < 1/2 from low (b+3))
  have ha : 2 < a := by unfold a; linarith [hs.2]
  obtain ⟨r,hr,hr1,he⟩ := fixed ha
  have hr0 : 0 < r := by linarith
  let ε := 4*Real.log (r+1/2)
  have hε : 0 < ε := mul_pos (by norm_num) (Real.log_pos (by linarith))
  refine ⟨ε,hε,?_⟩
  by_contra! hb
  have hb' : bblkT 2 ε ≤ b := by
    unfold RThrT gT BbufT DcT BlastT Blast at hb
    omega
  obtain ⟨M,hM⟩ := spine_bound (h:=h) hε hb' (by unfold h;omega)
  rw [hside] at hM
  let D := distR r s (1/2)*(1-r)^2
  have hD : 0 < D := by
    have hp : 0 < 1-r*s := by nlinarith [hs.2]
    have hq : 0 < 1-r*(1/2) := by linarith
    have hn : 0 < |s-1/2| := abs_pos.mpr (sub_ne_zero.mpr hs.2.ne)
    have ht := sub_pos.mpr hr1
    unfold D distR
    positivity
  let z := Real.exp (ε/4)/2
  have hz : 0 < z := by unfold z; positivity
  have hzr : z < r := by
    unfold z ε
    rw [mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0), Real.exp_log (by linarith : 0 < r + 1/2)]
    linarith
  have hq := (one_lt_div hz).mpr hzr
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (M / D) hq
  have he' := hk.trans (pow_lt_pow_right₀ hq (Nat.lt_succ_self k))
  rw [div_pow] at he'
  have hbad := (div_lt_div_iff₀ hD (pow_pos hz (k+1))).mp he'
  have hle := (lower (by linarith : 0 < a) hr0 hr1 he
    (show s ∈ Set.Icc (0:ℝ) 1 from ⟨hs.1,by linarith [hs.2]⟩)
    (show (1:ℝ)/2 ∈ Set.Icc (0:ℝ) 1 by constructor <;> norm_num) (k+1)).trans
      (hM (k+1) (by omega))
  apply hbad.not_ge
  exact (mul_assoc _ _ _).symm.le.trans hle

#print axioms unbounded
end CritFPTAS.Adv
namespace CritFPTAS.Adv
open ConcreteCA1.L
theorem joint {m : ℕ} (S : ℝ → ConcreteCA1.Slot 2 m)
    (hs : ∀ ε : ℝ, 0 < ε → (S ε).D.R₀ = RThrT 2 ε)
    (R₀ rb₀ : ℕ) (bexp₀ : ℕ → ℕ) :
    ¬ ∀ ε : ℝ, 0 < ε → (S ε).D.R₀ ≤ R₀ ∧ (S ε).D.rb₀ ≤ rb₀ ∧ ∀ rb, (S ε).D.bexp₀ rb ≤ bexp₀ rb := by
  intro h
  obtain ⟨ε,hε,hbad⟩ := unbounded R₀
  exact hbad.not_ge ((hs ε hε) ▸ (h ε hε).1)
theorem links (L : ℝ → SrcLink) (R₀ : ℕ) :
    ¬ ∀ ε : ℝ, 0 < ε → (DTrueAtOf 2 ε (L ε)).R₀ ≤ R₀ := by
  intro h
  obtain ⟨ε,hε,hbad⟩ := unbounded R₀
  exact hbad.not_ge (h ε hε)
#print axioms joint
#print axioms links
end CritFPTAS.Adv
end

-- B/Walls.lean
noncomputable section
namespace CritFPTAS.Adv
open SC.Phi Finset
set_option maxHeartbeats 1200000
variable {d : ℕ} {K : PhiConst2} {Pi : Finset ℕ} {I : IRec2 d}
def WallSlice4 (K : PhiConst2) (Pi : Finset ℕ) (I : IRec2 d) : Prop :=
  I.base.term.s ≤ I.base.term.e ∧ (∃ o ∈ Pi, I.base.term.s ≤ o ∧ o ≤ I.base.term.e) ∧
    (∀ r ∈ I.base.str, Disjoint (padIv K.g r.s r.e) (obsOf K.g Pi)) ∧
    (∀ o ∈ Pi, ¬ (I.base.first ≤ o ∧ o < I.base.term.s))
theorem weaken (h : WallCore4 K Pi I) : WallSlice4 K Pi I :=
  ⟨h.1,h.2.1,h.2.2.2.2.1,h.2.2.2.2.2⟩
def slice (a b : ℕ) : IRec2 2 :=
  let I := wallRun (d := 2) (by decide) b (0,1,0)
  { I with base := { I.base with term := {I.base.term with s := a}, tmark := a } }
theorem local_end {a : ℕ} (K : PhiConst2) (ha : a ∈ Pi) :
    WallSlice4 K Pi (slice a a) :=
  ⟨le_rfl,⟨a,ha,le_rfl,le_rfl⟩,(fun r hr => by cases hr),
    fun o _ h => (not_lt_of_ge (show a ≤ o from h.1)) h.2⟩
theorem gap (t : ℕ) (K : PhiConst2) (hg : 1 ≤ K.g) :
    Disjoint ((slice 0 0).base.pad K.toV1) ((slice t t).base.pad K.toV1) ↔ K.g < t := by
  change Disjoint (padIv K.g 0 0) (padIv K.g t t) ↔ K.g < t
  simp only [Finset.disjoint_left, padIv, ell0, mem_Icc]
  constructor
  · intro h
    by_contra! ht
    exact h (a := t-1) (by omega) (by omega)
  · intros _ _ _ _
    omega

theorem grade (a : ℕ) (K : PhiConst2) : (slice a a).base.cost K.toV1 = 2 := by
  change 1 + 0 + (a + 1 - a) + 0 + 0 + 0 = 2
  omega
theorem at_final (t : ℕ) : (slice t t).base.FromFinal (d := 2) [.ob 0 0 [], .ob t t []] :=
  ⟨rfl,[.ob 0 0 []],[],[],by simp,rfl,rfl,Or.inr ⟨t,t,[],rfl,rfl,rfl,rfl,Or.inr rfl⟩⟩
def dW0 (d : ℕ) (p : ℕ) : WWord d :=
  { s := p, e := p, N := 1, osp := 1, deg := 1, l := 0, jn := 0, sc := 0, stg := 0, rn := 0,
    hist := [], wint := [], st := .U2 p .F, mrk := false }

/-- Its completion by stage C0 and S.M, `CD` (`SCPhiWords.lean:469`). -/
def dW1 (d : ℕ) (p : ℕ) : WWord d :=
  { s := p, e := p, N := 1, osp := 1, deg := 1, l := 0, jn := 0, sc := 0, stg := 1, rn := 0,
    hist := [.rowC0, .sM], wint := [], st := .CD p, mrk := false }

/-- The original placement: two end sentinels and one word (`SCPhiWords.lean:576`). -/
def dSrc (d : ℕ) (p t : ℕ) : List (Item d) := [.ob 0 0 [], .wd (dW0 d p), .ob t t []]

/-- Its final (`SCPhiWords.lean:541`). -/
def dFin (d : ℕ) (p t : ℕ) : List (Item d) := [.ob 0 0 [], .wd (dW1 d p), .ob t t []]

/-- The final of `dSrc` is `dFin` (one stage C, `SCPhiWords.lean:469`). -/
theorem dFin_mem_finals (d : ℕ) (g p t : ℕ) : some (dFin d p t) ∈ finals g (dSrc d p t) := by
  have hs : (step g (dSrc d p t)).head? = some (some (dFin d p t)) := rfl
  have hp : pot (dSrc d p t) = 2 := rfl
  have hu : unfinishedAny (dSrc d p t) = true := rfl
  have hu1 : unfinishedAny (dFin d p t) = false := rfl
  unfold finals
  rw [hp]
  simp only [exec]
  rw [if_pos hu]
  exact List.mem_flatMap.mpr ⟨_, List.mem_of_mem_head? hs, by simp [hu1]⟩
theorem pair (t : ℕ) (K : PhiConst2) (hg : 1 ≤ K.g) (ht : K.g < t) :
    let π := fun i => slice i i
    let R : Finset ℕ := {0,t}
    ValidR2 K π (fun _ _ => True) R ∧ SelfNarrow π R ∧
      (∀ i ∈ R, WF4 K t (π i) ∧ WallSlice4 K (range (t+1)) (π i)) := by
  intro π R
  refine ⟨⟨?_,?_,?_,?_,?_,by simp,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · intro i hi j hj h
    simp only [R,mem_insert,mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact (h rfl).elim
    · exact (gap _ K hg).mpr ht
    · exact ((gap _ K hg).mpr ht).symm
    · exact (h rfl).elim
  · exact fun _ _ _ _ => disjoint_empty_right _
  · intro _ _ r hr; cases hr
  · intro _ _ a ha; exact (notMem_empty _ ha).elim
  · intro _ _ h; cases h
  · exact fun _ _ => List.nodup_nil
  · exact fun _ _ _ _ _ => disjoint_empty_right _
  · exact fun _ _ _ _ _ => disjoint_empty_right _
  · exact fun _ _ _ _ h => h
  · intro _ _ q h; cases h
  · intro _ _ q h; cases h
  · exact convRows_of_noOut fun x hx => by
      obtain ⟨i,_,hi⟩ := mem_rowsOf.mp hx
      cases hi
  · intro _ _ q h; cases h
  · intro i hi
    have hit : i ≤ t := by simp only [R,mem_insert,mem_singleton] at hi; omega
    refine ⟨?_,local_end K (mem_range.mpr (Nat.lt_succ_of_le hit))⟩
    refine ⟨rfl,Or.inr rfl,le_rfl,?_,Nat.zero_le _,?_,?_,?_,?_,?_⟩
    · intro r h; cases h
    · intro q h; cases h
    · intro h; cases h
    · rw [SuppOK4, if_pos (show (π i).base.tkind = .wall from rfl)]
      refine ⟨?_,empty_subset _⟩
      change padIv K.g i i ⊆ _
      intro a ha
      simp only [padIv, ell0, mem_Icc] at ha
      exact mem_range.mpr (by omega)
    · intro q h; cases h
    · intro q h; cases h

def row (u h : ℕ) (b : Bool) : RowD :=
  { pos := u, ch := .stop, term := .static, alt := some (h,b), traj := 0, rho := 0, qry := 0, tgt := none }
def stop (u t : ℕ) (b : Bool) : IRec2 2 :=
  ⟨⟨[(dW1 2 u).toRec], [u], { (recRun t 0) with s := t }, .wall, t, 0, [row u (t-u) b], 0, (1,0,0), 0, false⟩,
    [⟨u*7,u,false,.none,none,none,none,[]⟩]⟩

theorem ending {u t : ℕ} (K : PhiConst2) (hg : 1 ≤ K.g) (hu : K.g < u) (ht : u + K.g < t) :
    let Pi : Finset ℕ := {0,t}
    let I := stop u t true
    some (dFin 2 u t) ∈ finals K.g (dSrc 2 u t) ∧
    I.base.FromFinal (dFin 2 u t) ∧ WallSlice4 K Pi I ∧ WF4 K t I ∧
    Disjoint I.base.marks I.base.forb ∧ t ∈ (stop u t false).base.forb := by
  intro Pi I
  have hp : Disjoint (padIv K.g u u) (obsOf K.g Pi) := by
    simp only [Pi,obsOf,disjoint_left,mem_biUnion,mem_insert,mem_singleton,padIv,ell0,mem_Icc]
    rintro a ha ⟨o,ho,hs,he⟩
    omega
  refine ⟨dFin_mem_finals _ _ _ _,?_,?_,?_,?_,?_⟩
  · refine ⟨rfl,[.ob 0 0 []],[],[dW1 2 u], ?_,rfl,rfl,Or.inr ⟨t,t,[],rfl,rfl,rfl,rfl,Or.inr rfl⟩⟩
    exact fun x hx => ⟨u, by rw [List.mem_singleton.mp hx]; rfl⟩
  · refine ⟨le_rfl,⟨t,by simp [Pi],le_rfl,le_rfl⟩,?_,?_⟩
    · intro r hr; rw [List.mem_singleton.mp hr]; exact hp
    · intro o ho; change ¬ (u ≤ o ∧ o < t)
      simp only [Pi,mem_insert,mem_singleton] at ho
      omega
  · refine ⟨rfl,Or.inr rfl,show u ≤ t by omega,by simp [I,stop,row,legsEdgeCount],
      Nat.zero_le _,by simp [I,stop],?_,?_,?_,by simp [I,stop]⟩
    · intro h; cases h
    · rw [SuppOK4, if_pos (show I.base.tkind = .wall from rfl)]
      constructor
      · change padIv K.g u t ⊆ _
        intro a ha
        simp only [padIv, ell0, mem_Icc] at ha
        exact mem_range.mpr (by omega)
      · intro a ha
        simp [I,stop,row,IRec.wins,IRec.tgts,RowD.suppWin] at ha
        exact mem_range.mpr (by omega)
    · simp [I,stop,row,RowCouple,IRec.rowWord,dW1]
  · simp [disjoint_left,I,stop,IRec.marks,IRec.forb,row,RowD.forbWin]
    <;> intros <;> omega
  · simp [stop,IRec.forb,row,RowD.forbWin]
    <;> omega
def actualRow (u : ℕ) : RowD :=
  { pos := u, ch := .stop, term := .static, alt := none, traj := 0, rho := 0, qry := 0, tgt := none }
def actualStop (u t : ℕ) : IRec2 2 :=
  ⟨⟨[(dW1 2 u).toRec], [u], { (recRun t 0) with s := t }, .wall, t, 0, [actualRow u], 0, (1,0,0), 0, false⟩,
    [⟨u*7,u,false,.none,none,none,none,[]⟩]⟩

theorem preceding {u t : ℕ} (K : PhiConst2) (hg : 1 ≤ K.g) (hu : K.g < u) (ht : u + K.g < t) :
    let Pi : Finset ℕ := {0,t}
    let I := actualStop u t
    some (dFin 2 u t) ∈ finals K.g (dSrc 2 u t) ∧
    I.base.FromFinal (dFin 2 u t) ∧ WallSlice4 K Pi I ∧ WF4 K t I ∧
    I.base.Gst = t-u ∧ I.base.kDeg = 1 ∧ I.base.forb = ∅ := by
  intro Pi I
  have hp : Disjoint (padIv K.g u u) (obsOf K.g Pi) := by
    simp only [Pi,obsOf,disjoint_left,mem_biUnion,mem_insert,mem_singleton,padIv,ell0,mem_Icc]
    rintro a ha ⟨o,ho,hs,he⟩
    omega
  refine ⟨dFin_mem_finals _ _ _ _,?_,?_,?_,?_⟩
  · refine ⟨rfl,[.ob 0 0 []],[],[dW1 2 u], ?_,rfl,rfl,Or.inr ⟨t,t,[],rfl,rfl,rfl,rfl,Or.inr rfl⟩⟩
    exact fun x hx => ⟨u, by rw [List.mem_singleton.mp hx]; rfl⟩
  · refine ⟨le_rfl,⟨t,by simp [Pi],le_rfl,le_rfl⟩,?_,?_⟩
    · intro r hr; rw [List.mem_singleton.mp hr]; exact hp
    · intro o ho; change ¬ (u ≤ o ∧ o < t)
      simp only [Pi,mem_insert,mem_singleton] at ho
      omega
  · refine ⟨rfl,Or.inr rfl,show u ≤ t by omega,by simp [I,actualStop,actualRow,legsEdgeCount],
      Nat.zero_le _,by simp [I,actualStop],?_,?_,?_,by simp [I,actualStop]⟩
    · intro h; cases h
    · rw [SuppOK4, if_pos (show I.base.tkind = .wall from rfl)]
      constructor
      · change padIv K.g u t ⊆ _
        intro a ha
        simp only [padIv, ell0, mem_Icc] at ha
        exact mem_range.mpr (by omega)
      · exact empty_subset _
    · simp [I,actualStop,actualRow,RowCouple,IRec.rowWord,dW1]
  · simp [I,actualStop,IRec.Gst,IRec.kDeg,dW1,recRun,IRec.forb,actualRow,RowD.forbWin]
#print axioms preceding
#print axioms pair
#print axioms ending
end CritFPTAS.Adv
end

-- B/Packet.lean
/- Proposed parallel M2 interface. Clause bodies copied from AHRDv2Model except
reqexp and the reindexing in realSD. There is no change of the Q hit or norm fields. -/
noncomputable section
namespace CritFPTAS.AH
open Finset MeasureTheory
variable {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ}
set_option maxHeartbeats 2200000
open Classical in
structure PacketHyps (hd : 2 ≤ d) {P : DirectedProblem V d} {Qd : Quadrature d m}
    {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ} (𝓜 : RDModel2 P Qd t H Qlen r₁ κ c B) (π : Word d t → Equiv.Perm 𝓜.base.Hd) (K : RDConst)
    (ε ξ Ccap : ℝ) (Dp : V → ℝ) (rb bexp n : ℕ) (s T : ℝ) (R : ℕ) : Prop where
  kid : ∀ (α : ℕ × ℕ × ℕ) (w : Word d t), P.live w →
    ∑ ρ, (postW Qd w ρ : ℂ) * ∑ k ∈ range (𝓜.base.degZ + 1), 𝓜.base.Φv w ρ α k 1 =
      ((coefFn P Qd R Dp rb bexp n T α t w : ℝ) : ℂ)
  kbd : ∀ u : Fin 3 → ℂ, (∀ i, ‖u i‖ ≤ K.ρu) → ∀ z : ℂ, ‖z‖ ≤ Real.exp K.ν →
    ∀ v ∈ InterpLog.tube K.rv,
      ∑ w : Word d t, liveMass (P.toTree hd) w *
          ‖∑ ρ, (postW Qd w ρ : ℂ) * 𝓜.base.phiAt w ρ u z v‖ ^ 2 ≤
        (K.CB * (2 * (n : ℝ) + 2) ^ K.CB * Real.exp (K.CB * T)) ^ 2
  hol : IsOpen 𝓜.base.dom ∧ InterpLog.tube K.rv ⊆ 𝓜.base.dom ∧
    ∀ w ρ α k, DifferentiableOn ℂ (𝓜.base.Φv w ρ α k) 𝓜.base.dom
  deg : ∀ w ρ (α : ℕ × ℕ × ℕ) k, α ∉ boxU 𝓜.base.degU ∨ 𝓜.base.degZ < k → 𝓜.base.Φv w ρ α k = 0
  phidef : ∀ (w : Word d t), P.live w → ∀ ρ (α : ℕ × ℕ × ℕ) (k β : ℕ),
    α.1 + α.2.1 + α.2.2 ≤ H → k ≤ H → β ≤ H →
    Integrable (fun η => coefRet α k β
      (∑ 𝔭 ∈ univ.filter (𝓜.base.PValid w ρ η), 𝓜.base.wPl w ρ η 𝔭)) 𝓜.base.μΦ ∧
    taylorCoef β (𝓜.base.Φv w ρ α k) =
      ((maskV P n T t w * cstar d * P.dampU Dp rb bexp t w : ℝ) : ℂ) *
        ∫ η, coefRet α k β (∑ 𝔭 ∈ univ.filter (𝓜.base.PValid w ρ η), 𝓜.base.wPl w ρ η 𝔭)
          ∂𝓜.base.μΦ
  rd4 : ∀ w ρ η, PlacementLawsCore (𝓜.base.toPD ξ w ρ η)
  names : ∀ n, (∀ a, 𝓜.base.nIv n = some a →
      𝓜.base.pad n = univ.filter (fun τ : Fin (t + 1) => (τ : ℕ) ∈ a.times) ∧
      (a.cls = false → a.off + 1 = a.len) ∧
      (a.cls = true ↔ ∃ x, 𝓜.base.nKind n = NKind.D x) ∧
      (a.cls = true → ((procTime a : Fin (t + 1)) : ℕ) < t)) ∧
    (𝓜.base.nIv n = none → H < (𝓜.base.pad n).card)
  xsplit : ∀ w ρ η n,
    (∀ x, 𝓜.base.nKind n = NKind.D x → ∀ a, 𝓜.base.nIv n = some a →
      𝓜.base.xImp w ρ η n = MvPolynomial.C ((1 - (d : ℂ) *
        (if slotChron w (procTime a) = some x then 1 else 0)) * 𝓜.Bsl w η (procTime a) x) *
        𝓜.base.coef w ρ η n) ∧
    ((𝓜.base.nKind n = NKind.O ∨ 𝓜.base.nKind n = NKind.P) →
      𝓜.base.xImp w ρ η n = MvPolynomial.C (𝓜.fore w η n) * 𝓜.base.coef w ρ η n)
  reindex : ∀ w, P.live w → ∀ h, 𝓜.base.hLaw ξ (π w h) = 𝓜.base.hLaw ξ h
  issuedSub : ∀ w, P.live w → ∀ ρ η, 𝓜.base.issued w ρ η ⊆ (𝓜.base.toPD ξ w ρ η).candidates
  packet : (K.Caux + 1) * H ≤ cutL Ccap n s →
    ∀ w, P.live w → ∀ ρ η (α : ℕ × ℕ × ℕ) (k β : ℕ),
    α.1 + α.2.1 + α.2.2 ≤ H → k ≤ H → β ≤ H →
      (∑ h : 𝓜.base.Hd, (𝓜.base.hLaw ξ h : ℂ) * ∑ hits : Fin (t+1) → Fin (H+1),
        (∏ τ : Fin (t+1), (revHitLaw d H κ c τ (hits τ) : ℂ)) *
        ∑ x : Fin t → Fin (4+4) → ReqLab Qlen d,
          (∏ j, ∏ i, (reqLabLaw d B Qlen (x j i) : ℂ)) *
          coefRet α k β (𝓜.base.Qb w ρ η h x *
            𝓜.base.Sb ξ w ρ η (π w h) hits * 𝓜.Db2 ξ w ρ η (π w h) hits)) =
      (∑ h : 𝓜.base.Hd, (𝓜.base.hLaw ξ h : ℂ) * ∑ hits : Fin (t+1) → Fin (H+1),
        (∏ τ : Fin (t+1), (revHitLaw d H κ c τ (hits τ) : ℂ)) *
        coefRet α k β (truncE (cutL Ccap n s) (𝓜.base.Qiss w ρ η (𝓜.base.Wof h) (𝓜.base.ξof h)) *
          𝓜.base.Sb ξ w ρ η h hits * 𝓜.Db2 ξ w ρ η h hits))
  cert : ∀ w ρ η, ∀ cl ∈ (𝓜.base.toPD ξ w ρ η).candidates,
    setE1 (𝓜.base.wrec w ρ η cl.1) ≠ 0 → cl ∈ 𝓜.base.issued w ρ η
  aux : ∀ w ρ η,
    (∀ R μ, μ ∈ (𝓜.base.wrec w ρ η R).support → μ 5 ≤ K.Caux * μ 3) ∧
    (∀ n μ, μ ∈ (𝓜.base.xImp w ρ η n).support → μ 5 = 0 ∧ (𝓜.base.pad n).card ≤ μ 3)
  r18 : ∀ w ρ η (a : SchedInterval (t + 1) H) (k l G : ℕ) (kd : Option (Fin d)),
    ∑ n ∈ (𝓜.base.namesOf a).filter (fun n => 𝓜.base.nShape n = (k, l, G) ∧
        (match kd with
          | none => 𝓜.base.nKind n = NKind.O ∨ 𝓜.base.nKind n = NKind.P
          | some x => 𝓜.base.nKind n = NKind.D x)),
      l1Norm (𝓜.base.coef w ρ η n) ≤
      K.Cε ^ k * Real.exp (ε * ((a.len : ℝ) + l + G)) * thetaW d ^ l * ((d : ℝ) ^ G)⁻¹
  r18hom : ∀ w ρ η n μ, μ ∈ (𝓜.base.coef w ρ η n).support →
    uDeg μ = (𝓜.base.nShape n).1 ∧ μ 4 = 0 ∧ μ 5 = 0
  length : ∀ n a, 𝓜.base.nIv n = some a →
    1 ≤ (𝓜.base.nShape n).1 ∧ (𝓜.base.nShape n).2.2 ≤ a.len ∧
      a.len ≤ (𝓜.base.nShape n).2.2 + (𝓜.base.nShape n).2.1 + K.Clen * (𝓜.base.nShape n).1 ∧
      (∀ x, 𝓜.base.nKind n = NKind.D x → (𝓜.base.nShape n).2.2 ≤ a.off)
  fore : ∀ w η n a, 𝓜.base.nIv n = some a →
    (𝓜.base.nKind n = NKind.P → ‖𝓜.fore w η n‖ ≤ 𝓜.Wenv w η a.start a.len) ∧
    (𝓜.base.nKind n = NKind.O → ‖𝓜.fore w η n‖ ≤ 𝓜.Wenv w η a.start a.len ^ 2)
  envBd : ∀ w η s' m', 0 ≤ 𝓜.Wenv w η s' m' ∧ 𝓜.Wenv w η s' m' ≤ K.Wmax
  bslBd : ∀ w η j x, ‖𝓜.Bsl w η j x‖ ≤ K.Bmax
  locl : ∀ w w' (ρ ρ' : Fin t → Fin m) η,
    ((∀ τ : ℕ, slotChron w τ = slotChron w' τ) → ∀ n, 𝓜.fore w η n = 𝓜.fore w' η n) ∧
    ((∀ τ : ℕ, slotChron w τ = slotChron w' τ) → ∀ s' m', 𝓜.Wenv w η s' m' = 𝓜.Wenv w' η s' m') ∧
    (∀ j, (∀ τ : ℕ, τ < j → slotChron w τ = slotChron w' τ) → ∀ x, 𝓜.Bsl w η j x = 𝓜.Bsl w' η j x) ∧
    (∀ n a, 𝓜.base.nIv n = some a → a.cls = false → (∀ τ : ℕ, slotChron w τ = slotChron w' τ) →
      (∀ k : Fin t, (k : ℕ) ∈ a.times → letterAt w k = letterAt w' k ∧ ρ (Fin.rev k) = ρ' (Fin.rev k)) →
      𝓜.base.coef w ρ η n = 𝓜.base.coef w' ρ' η n) ∧
    (∀ n a, 𝓜.base.nIv n = some a → a.cls = true →
      (∀ k : Fin t, (k : ℕ) < procTime a → letterAt w k = letterAt w' k ∧
        ρ (Fin.rev k) = ρ' (Fin.rev k)) →
      𝓜.base.coef w ρ η n = 𝓜.base.coef w' ρ' η n)
  pcent : ∀ n a, 𝓜.base.nIv n = some a → 𝓜.base.nKind n = NKind.P →
    ∀ (w : Word d t) (ρ : Fin t → Fin m) (η : 𝓜.base.ΦHid),
    ∑ w' : Word d t, ∑ ρ' : Fin t → Fin m,
      (if (∀ τ : ℕ, slotChron w τ = slotChron w' τ) ∧
          (∀ k : Fin t, (k : ℕ) ∉ a.times → letterAt w k = letterAt w' k ∧
            ρ (Fin.rev k) = ρ' (Fin.rev k))
        then ((∏ k ∈ univ.filter (fun k : Fin t => (k : ℕ) ∈ a.times),
          (d : ℝ) * genLaw Qd (letterAt w' k) (ρ' (Fin.rev k)) : ℝ) : ℂ) else 0) •
        𝓜.base.coef w' ρ' η n = 0
  r19 : R19Int P Qd n T t 𝓜.base.μΦ 𝓜.Wenv K.c19 K.C19
  b26 : B26Int P Qd n T t 𝓜.base.μΦ 𝓜.Bsl K.c26 K.C26
  r10 : ∀ c₀, 0 < c₀ → K.B10 c₀ ≤ B →
    Integrable (fun η => bareE P Qd n T t (fun w ρ => ∑ h : 𝓜.base.Hd, 𝓜.base.hLaw ξ h *
      Real.exp (c₀ * 𝓜.base.reqCount w ρ η h))) 𝓜.base.μΦ ∧
    ∫ η, bareE P Qd n T t (fun w ρ => ∑ h : 𝓜.base.Hd, 𝓜.base.hLaw ξ h *
      Real.exp (c₀ * 𝓜.base.reqCount w ρ η h)) ∂𝓜.base.μΦ ≤
      Real.exp (K.C10 c₀ B * (scaleL n s + T))
  hitsucc : ∀ w ρ η h j x, 𝓜.base.hitb w ρ η h j x → ∃ i, firstPiece (List.ofFn (x i).2) ≠ [] ∧
    𝓜.base.succ w ρ η h j i (firstPiece (List.ofFn (x i).2))
  realSD : ∀ η (Hh : V × MoveType V d → Fin m) (h : 𝓜.base.Hd) (y : Fin 6 → ℂ),
    y ∈ polyDisc (K.ru B) (K.rz B) (K.rvv B) (K.re B) → ∀ w : Word d t, P.live w →
    ∀ D ∈ jointSupp P (readTable P H κ c B Qlen r₁) t w,
      pathScalar P (readTable P H κ c B Qlen r₁) (𝓜.base.yS η Hh h y) t w D =
        MvPolynomial.aeval y (𝓜.base.Sb ξ w (fun j => Hh (depKey P w j)) η (π w h)
          (revHits P H κ c B Qlen r₁ w D)) ∧
      pathScalar P (readTable P H κ c B Qlen r₁) (𝓜.base.yD η Hh h y) t w D =
        MvPolynomial.aeval y (𝓜.Db2 ξ w (fun j => Hh (depKey P w j)) η (π w h)
          (revHits P H κ c B Qlen r₁ w D))
  realQ : ∀ η (Hh : V × MoveType V d → Fin m) (h : 𝓜.base.Hd) (y : Fin 6 → ℂ),
    y ∈ polyDisc (K.ru B) (K.rz B) (K.rvv B) (K.re B) → ∀ w : Word d t, P.live w →
    ∀ D ∈ jointSupp P (readTable P H κ c B Qlen r₁) t w,
    ∀ x : Fin t → (readLabKernel P H κ c B Qlen r₁).Lab,
      (∀ j, labStepW P (readLabKernel P H κ c B Qlen r₁) (stepHist t w j).2 (w j) (D j) (x j) ≠ 0) →
      (𝓜.base.scaleQ : ℂ) * inner ℂ 𝓜.base.vQ
          (labJointProd P (𝓜.base.MQ η Hh h y) t w D x 𝓜.base.uQ) =
        MvPolynomial.aeval y (𝓜.base.Qb w (fun j => Hh (depKey P w j)) η h x) ∧
      labHitCount P (𝓜.base.hitQ η Hh h) t w D x =
        (univ.filter fun j => 𝓜.base.hitb w (fun j => Hh (depKey P w j)) η h j (x j)).card
  oth : (∀ o, 0 ≤ 𝓜.base.othLaw o) ∧ ∑ o, 𝓜.base.othLaw o = 1
  qdeg : ∀ w ρ η (h : 𝓜.base.Hd) x μ, μ ∈ (𝓜.base.Qb w ρ η h x).support → μ 5 ≤ cutL Ccap n s
  normQ : ‖𝓜.base.uQ‖ ≤ 1 ∧ ‖𝓜.base.vQ‖ ≤ 1 ∧ 0 ≤ 𝓜.base.scaleQ ∧
    𝓜.base.scaleQ ≤ Real.exp (K.CQs B Ccap * scaleL n s) ∧
    ∀ η Hh h y, y ∈ polyDisc (K.ru B) (K.rz B) (K.rvv B) (K.re B) → ∀ t' p c' ℓ x o,
      ‖𝓜.base.MQ η Hh h y t' p c' ℓ x o‖ ≤ if 𝓜.base.hitQ η Hh h t' p c' ℓ x o then 2 else 1
  meas : (∀ (w : Word d t) (ρ : Fin t → Fin m) (h : 𝓜.base.Hd) (hits : Fin (t + 1) → Fin (H + 1))
      (y : Fin 6 → ℂ),
      Measurable (fun η => MvPolynomial.aeval y (𝓜.base.Sb ξ w ρ η h hits)) ∧
      Measurable (fun η => MvPolynomial.aeval y (𝓜.Db2 ξ w ρ η h hits))) ∧
    (∀ (w : Word d t) (ρ : Fin t → Fin m) (h : 𝓜.base.Hd) (x : Fin t → Fin (4 + 4) → ReqLab Qlen d)
      (y : Fin 6 → ℂ), Measurable (fun η => MvPolynomial.aeval y (𝓜.base.Qb w ρ η h x))) ∧
    (∀ w ρ (h : 𝓜.base.Hd) j x, MeasurableSet {η | 𝓜.base.hitb w ρ η h j x}) ∧
    (∀ (Hh : V × MoveType V d → Fin m) (h : 𝓜.base.Hd) (y : Fin 6 → ℂ) t' p c' ℓ o,
      Measurable (fun η => 𝓜.base.yS η Hh h y t' p c' ℓ o) ∧
      Measurable (fun η => 𝓜.base.yD η Hh h y t' p c' ℓ o)) ∧
    (∀ (Hh : V × MoveType V d → Fin m) (h : 𝓜.base.Hd) (y : Fin 6 → ℂ) (w : Word d t) D x,
      Measurable (fun η => inner ℂ 𝓜.base.vQ (labJointProd P (𝓜.base.MQ η Hh h y) t w D x 𝓜.base.uQ))) ∧
    (∀ (Hh : V × MoveType V d → Fin m) (h : 𝓜.base.Hd) (w : Word d t) D x (M : ℕ),
      MeasurableSet {η | labHitCount P (𝓜.base.hitQ η Hh h) t w D x ≤ M}) ∧
    (∀ (w : Word d t) (s' m' : ℕ), Measurable (fun η => 𝓜.Wenv w η s' m')) ∧
    (∀ (w : Word d t) (j : ℕ) (x : Fin d), Measurable (fun η => 𝓜.Bsl w η j x))

end CritFPTAS.AH
namespace CritFPTAS.CA1B
open Finset MeasureTheory AH ShortShared4
def ReadP (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m) (R : ℕ)
    (Adm : ℕ → ℕ → Prop) : Prop :=
  ∃ rb₀ : ℕ, ∀ rb : ℕ, rb₀ ≤ rb → ∃ bexp₀ : ℕ, ∀ bexp : ℕ, bexp₀ ≤ bexp →
  ∀ ε : ℝ, 0 < ε →
  ∃ K : RDConst, K.Ok ∧
  ∀ (ξ : ℝ) (κ c : ℚ) (B : ℕ) (CH CQ Ccap : ℝ) (r₁ : ℕ),
    ReadoutAdm d K rb ξ κ c B CH CQ Ccap r₁ → 1 ≤ CH → 1 ≤ CQ →
  ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ) (n t : ℕ)
    (s T : ℝ), 0 < s → s < 1 / 2 → P.S.card ≤ n → Adm (Fintype.card V) n →
    P.DampSandwich (fun v => (Dp v : ℝ)) n → 0 ≤ T → 1 ≤ t →
    ∃ 𝓜 : RDModel2 P Qd t (cutL CH n s) (cutL CQ n s) r₁ κ c B,
      ∃ π, PacketHyps hd 𝓜 π K ε ξ Ccap (fun v => (Dp v : ℝ)) rb bexp n s T R

def HReadP (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m) : Prop :=
  ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R → ReadP d hd Qd R admCard
def PosBridge : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m) (R : ℕ) (Adm : ℕ → ℕ → Prop),
    ReadP d hd Qd R Adm → CoefReadOnPos d hd Qd R Adm
end CritFPTAS.CA1B
end

-- B/Threshold.lean
noncomputable section
namespace CritFPTAS.CA1B
open ConcreteCA1 ConcreteCA1.L
variable {d m : ℕ}
def UnifThrS (S : ℝ → Slot d m) (R₀ rb₀ : ℕ) (bexp₀ : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → (S ε).D.R₀ ≤ R₀ ∧ (S ε).D.rb₀ ≤ rb₀ ∧ ∀ rb, (S ε).D.bexp₀ rb ≤ bexp₀ rb
def external (s : Slot d m) : Slot d m :=
  { s with D := { s.D with R₀ := 1, rb₀ := 97, bexp₀ := fun r => 2*r+2 } }
theorem external_ok (s : ℝ → Slot d m) :
    UnifThrS (fun ε => external (s ε)) 1 97 (fun r => 2*r+2) :=
  fun _ _ => ⟨le_rfl, le_rfl, fun _ => le_rfl⟩
theorem stress (s : ℝ → Slot 2 m) (b : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ b < RThrT 2 ε ∧ (external (s ε)).D.R₀ = 1 := by
  obtain ⟨ε,h,g⟩ := Adv.unbounded b
  exact ⟨ε,h,g,rfl⟩
theorem union_cost (R : ℕ) (hr : 1 ≤ R) (S : Finset ℕ) :
    S.card ≤ (S.biUnion (fun i => Finset.Ico i (i+R))).card := by
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_Ico.mpr ⟨le_rfl,by omega⟩⟩
theorem packed (R g : ℕ) (hr : 1 ≤ R) (S : Finset ℕ) :
    (S.biUnion (fun i => Finset.Icc i (i+g))).card ≤
    (S.biUnion (fun i => Finset.Ico i (i+R))).card * (g+1) := by
  refine le_trans Finset.card_biUnion_le ?_
  have hlen : ∀ x : ℕ, x + g + 1 - x = g + 1 := by intro x; omega
  simpa [Nat.card_Icc, hlen] using Nat.mul_le_mul_right (g+1) (union_cost R hr S)
#print axioms external_ok
#print axioms stress
#print axioms union_cost
#print axioms packed
end CritFPTAS.CA1B

namespace CritFPTAS.CA1B
-- Equality only after the paired sign projection. The unsigned unit is unique.
theorem correlated (s a b : ℚ) :
    ((1+s)*(1-a+b) + (1-s)*(1+a-b))/2 = 1-s*a+s*b := by ring
theorem independent (s a : ℚ) :
    ((1+s)*(1-a)+(1-s)*(1-a)+(1+s)*(1+a)+(1-s)*(1+a))/4 = 1 := by ring
-- Exact d=2 posterior checks by multilinearity of the relevant branch.
theorem rankOne (p v : ℚ) (h : v = 2*(1/3 : ℚ)) (hp : p = 1/3) :
    (5/6)*(v-p) = 5/18 ∧ (5/6)*(v-p) ≠ (5/6)*(1/2-p) := by
  subst v p
  norm_num
theorem cross : (45:ℚ)/116*(0-1/3)*(0-1/3) = 5/116 := by norm_num
theorem scalarLoss : ((1:ℚ)/2 + (-1/2)) = 0 ∧ ((1:ℚ)/2)^2 + (-1/2)^2 ≠ 0 := by norm_num
theorem thresholdSlack (x : ℚ) (h : 0 < x) (h' : x ≤ 1/100) :
    13*(1-(1-x/4)*(1-x/4)) < 1 := by nlinarith
#print axioms correlated
#print axioms independent
#print axioms rankOne
#print axioms cross
#print axioms thresholdSlack
end CritFPTAS.CA1B
end

-- B/Static.lean

noncomputable section
namespace CritFPTAS.ConcreteD.Adv
open Finset MeasureTheory CritFPTAS.SC.Phi CritFPTAS.AH
section Rows

variable {V : Type} [Fintype V] [DecidableEq V] {d t co nR : ℕ} (P : DirectedProblem V d) (Cm Cp : ℕ)
open Classical in
/-- **The forecast envelope** `W_{s,m} = max |fv|` over the compared forecasts of the subintervals and offsets
inside `[s, s+m)`, zero if there are none (`readout.md:45` "the maximum absolute static side forecast used for
possible subintervals and offsets of this interval starting at `s`, with zero for missing alternatives"). -/
def wStat (w : Word d t) (rp : RowRep V d t co nR) (σ : Finset V) (s m' : ℕ) : ℝ :=
  (((rowsV d t co nR).filter (fun i => s ≤ i.st ∧ i.st + i.len ≤ s + m')).sup
    (fun i => Real.toNNReal |bvR P Cm Cp w rp σ i|) : NNReal)

/-- **The static directional slot value** `B_{jx}` = the forecast difference of the directional row, the static
value `1` on an empty directional cut (`readout.md:72`: "`B_{jx}` denotes the forecast difference alone";
"the static price of dummies and empty cuts"). -/
def bsStat (w : Word d t) (rp : RowRep V d t co nR) (σ : Finset V) (j : ℕ) (x : Fin d) : ℂ :=
  if h : j < t + 1 then ((bvR P Cm Cp w rp σ (.inr (⟨j, h⟩, x)) : ℝ) : ℂ) else 0

end Rows

section OfRows
variable {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} {K2 : PhiConst2} {P : DirectedProblem V d}
  {t : ℕ}
/-- **The RD13 forecast data of an instance** from its row representations (adapter A-ROWS). -/
def ofStatic (A : InstA m K2 P t) (Cm Cp : ℕ) {co nR : ℕ}
    (rep : Word d t → StopsDat A.K A.X.toV2 → AtomA A → RowRep V d t co nR) :
    RD13L.FcData d t (Finset V) (St13 A) (Idx13 d t co nR) where
  rows _ _ := rowsV d t co nR
  st _ _ i := i.st
  len _ _ i := i.len
  R _ _ _ := 0
  fv w σ τ i := bvR P Cm Cp w (repAt A rep w τ) σ i
  Bv w σ τ i := bvR P Cm Cp w (repAt A rep w τ) σ i
  A _ _ _ _ _ := 0
  E _ _ _ _ _ := 0
  W w σ τ s m' := wStat P Cm Cp w (repAt A rep w τ) σ s m'
  Bs w σ τ j x := bsStat P Cm Cp w (repAt A rep w τ) σ j x
end OfRows
def N16RowsStmt (d : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} {K2 : PhiConst2} {P : DirectedProblem V d} {t : ℕ}
    (A : InstA m K2 P t) (Cm Cp co nR : ℕ)
    (rep : Word d t → StopsDat A.K A.X.toV2 → AtomA A → RowRep V d t co nR),
    (ofStatic A Cm Cp rep).N16 P

/-- Node `wcover_rows` (D23; `readout.md:45`): the maximum-type envelope is covered by the subinterval forecasts,
at a constant `C_W` fixed before the instance. -/
def WCoverRowsStmt (d : ℕ) : Prop :=
  ∃ CW : ℝ, 0 < CW ∧
  ∀ {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} {K2 : PhiConst2} {P : DirectedProblem V d} {t : ℕ}
    (A : InstA m K2 P t) (Cm Cp co nR : ℕ)
    (rep : Word d t → StopsDat A.K A.X.toV2 → AtomA A → RowRep V d t co nR),
    (ofStatic A Cm Cp rep).WCover P CW

/-- Node `bcover_rows` (D24; `readout.md:72`): the slot values are covered by the directional rows (static unit
rows on empty cuts included), at constants `C`, `B` fixed before the instance. -/
def BCoverRowsStmt (d : ℕ) : Prop :=
  ∃ CBs Bdum : ℝ, 0 < CBs ∧ 0 ≤ Bdum ∧
  ∀ {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} {K2 : PhiConst2} {P : DirectedProblem V d} {t : ℕ}
    (A : InstA m K2 P t) (Cm Cp co nR : ℕ)
    (rep : Word d t → StopsDat A.K A.X.toV2 → AtomA A → RowRep V d t co nR)
    (Zw : Word d t → ℝ), (ofStatic A Cm Cp rep).BCover P CBs Bdum Zw

/-- Node `meas_rows` (D29; RD13 measurability): the forecast data read at `(σ′, env)` are measurable (they
depend on the discrete coordinates `σ′`, `datOf`, atom only; `K₂.Ok` makes `𝒜(u)` measurable). -/
def MeasRowsStmt (d : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} {K2 : PhiConst2} {P : DirectedProblem V d} {t : ℕ}
    (A : InstA m K2 P t), K2.Ok → ∀ (Cm Cp co nR : ℕ)
    (rep : Word d t → StopsDat A.K A.X.toV2 → AtomA A → RowRep V d t co nR),
    (∀ w s' m', Measurable (fun η => (ofStatic A Cm Cp rep).W w (sp13 A η) (env13 A η) s' m')) ∧
    (∀ w j x', Measurable (fun η => (ofStatic A Cm Cp rep).Bs w (sp13 A η) (env13 A η) j x'))
theorem n16_stat {d : ℕ} : N16RowsStmt d := by
  intro V _ _ m K2 P t A Cm Cp co nR rep w _hw σ τ i _hi
  simp [ofStatic,RD13L.rowTel]
theorem smaller (B κ : ℝ) (R : ℕ) (A E : ℕ → ℝ) :
    RD13L.rowBr κ B 0 (fun _ => 0) (fun _ => 0) ≤ RD13L.rowBr κ B R A E := by
  simp only [RD13L.rowBr,range_zero,sum_empty,add_le_add_iff_left]
  exact Finset.sum_nonneg fun _ _ => by positivity
open ConcreteD4
def N17Static4Stmt (d : ℕ) : Prop :=
  SCLevels.LVN17Stmt d →
  ∀ (rc : RowCst), 3 ≤ rc.Cm → 3 ≤ rc.Cp → SCTransport.IsPathCost d rc.Z₃ → 0 ≤ rc.mult →
    0 < rc.C15 → 0 < rc.κ → 1 ≤ rc.co →
  ∃ (Z : SCTransport.PathFam) (κ' : ℝ) (c17 C17 : ℝ → ℝ), SCTransport.IsPathCost d Z ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ L : List V, SCB26.zN5Fam d V G L ≤ Z V G L) ∧
    0 < κ' ∧ (∀ b, 0 < b → 0 < c17 b) ∧ (∀ b, 0 < b → 0 ≤ C17 b) ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} {K2 : PhiConst2} {P : DirectedProblem V d} {t : ℕ}
      (A : InstA m K2 P t)
      (rep : Word d t → StopsDat A.K A.X.toV2 → AtomA A → RowRep V d t rc.co rc.nR),
      (∀ w, (P.bareRun w).isSome → ∀ dat a, RepOK (P := P) rc w (rep w dat a)) →
      (∀ w, (P.bareRun w).isSome → ∀ dat a,
        PerLevelN15 (P := P) rc.C15 rc.κ w (rep w dat a) rc.Cm rc.Cp) →
      (∀ w, (P.bareRun w).isSome → ∀ dat a, EllOnS4 P (rep w dat a)) →
      Probe2A5.N17R3 P t (fun _ => μ13 P) (Probe2A5.zWord P Z) ((ofStatic A rc.Cm rc.Cp rep).score κ')
        c17 C17
open ConcreteD4
theorem n17_transfer {d : ℕ} (hd : 2 ≤ d) (h : ConcreteD4.N17Rows4Stmt d) : N17Static4Stmt d := by
  intro lv rc h1 h2 h3 h4 h5 h6 h7
  obtain ⟨Z,κ,c,C,hZ,hZ',hκ,hc,hC,hs⟩ := h lv rc h1 h2 h3 h4 h5 h6 h7
  refine ⟨Z,κ,c,C,hZ,hZ',hκ,hc,hC,?_⟩
  intro V _ _ m K2 P t A rep hok h15 hell
  have hm (τ : St13 A) (σ : Finset V) : 0 ≤ μ13 P σ := by
    unfold μ13 Hid2.spinLaw AH.gibbsW
    split_ifs
    · exact div_nonneg (pow_nonneg (lamc_pos hd).le _) (Z_pos (lamc_pos hd).le P.S).le
    · exact le_rfl
  have hsc : ∀ b : ℝ, 0 < b → ∀ w : Word d t, (P.bareRun w).isSome → ∀ σ τ,
      (ofStatic A rc.Cm rc.Cp rep).score κ b w σ τ ≤
        1 * (ofRows A rc.Cm rc.Cp rep).score κ b w σ τ := by
    intro b _ w _ σ τ
    rw [one_mul]
    exact Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (smaller _ _ _ _ _) (Real.exp_pos _).le
  have z := RD13L.rd13_n17_mono d V P t (Finset V) (St13 A) (fun _ => μ13 P)
    _ _ _ (fun _ => 1) c C hm (fun _ _ => zero_lt_one) (fun b hb => (hc b hb).le) hsc
    (hs A rep hok h15 hell)
  simpa only [div_one] using z
#print axioms n17_transfer
end CritFPTAS.ConcreteD.Adv
end

-- B/Contracts.lean
/-! CA1 v2B design signatures, not an implementation of the data producers.
Types here use the existing root. Keep signatures after the proposed WallSlice and trace edits.
`Spec` and `Produce` below are goals, not assumptions or instances. -/
noncomputable section
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
namespace CritFPTAS.CA1B
open Finset MeasureTheory AH SC.Phi ReadoutAsm ReadoutAsm4 ConcreteCA1 ConcreteD ConcreteD4
variable {d m : ℕ}
abbrev Multi := ℕ × ℕ × ℕ
abbrev Code (d : ℕ) := List (Fin (d+2))
abbrev Pt (d m t : ℕ) := Word d t × (Fin t → Fin m)
def geom (x : Instc d) (w : Word d x.t) := SCB25.permBare x.P w
structure Source (d t : ℕ) where
  starts : Finset (Fin t)
  raw : Code d
  span : Finset ℕ
  marks : Finset (Fin t)
  udeg : Multi
  neg : Bool
  deriving DecidableEq
structure History (d t : ℕ) where
  pieces : List (Source d t)
  pivots : List ℕ
  blockers : List ℕ
  trace : Code d
  rows : List (RowD × RowX d)
  udeg : Multi
  cont : ℕ
  deriving DecidableEq
structure More (d m : ℕ) where
  K : RDConst
  CD : CstD
  c : ℕ
  slots : ℕ → Slot d m
  order : Par → Instc d → ℕ
def selected (b : More d m) (p : Par) (x : Instc d) := external (b.slots (b.order p x))
def family (hd : 2 ≤ d) (Q : Quadrature d m) (b : More d m) (p : Par) (x : Instc d) :=
  famA (Qd := Q) hd (selected b p x)
def allowed (ε : ℝ) (b : More d m) (p : Par) (x : Instc d) : Prop :=
  1 ≤ p.R ∧ 97 ≤ p.rb ∧ 2*p.rb+2 ≤ p.bexp ∧ p.ε = ε ∧
  ReadoutAdm d b.K p.rb p.ξ p.κ p.c p.B p.CH p.CQ p.Ccap p.r₁ ∧ 1 ≤ p.CH ∧ 1 ≤ p.CQ ∧
  0 < x.s ∧ x.s < 1/2 ∧ x.P.S.card ≤ x.n ∧ admCard (Fintype.card x.V) x.n ∧
  x.P.DampSandwich x.Dr x.n ∧ 0 ≤ x.T ∧ 1 ≤ x.t
abbrev Output (Q : Quadrature d m) (p : Par) (x : Instc d) :=
  RDModel2 x.P Q x.t (cutL p.CH x.n x.s) (cutL p.CQ x.n x.s) p.r₁ p.κ p.c p.B
structure Issue (V : Type) (d t : ℕ) where
  atStep : Fin t
  trial : Fin 8
  witness : List V
  support : Finset (Fin (t+1))
  payload : Code d
  recipient : ℕ × ℕ
  weight : RPol
  deriving DecidableEq
abbrev Event (V St : Type) (d t : ℕ) := Word d t → Finset V → St → Finset (ℕ × ℕ)
abbrev Aux (m : ℕ) {K2 : PhiConst2} (p : Par) (x : Instc d)
    (A : InstA m K2 x.P x.t) :=
  RD4L.D7Rest m x.P x.t (cutL p.CH x.n x.s) (cutL p.CQ x.n x.s) p.r₁ p.κ p.c p.B
    (Hid2.Hid0 A.X.toV2) (HdA A) (NmA A) (wK (RD4V4.N4 A.K x.P A.X A.Gn A.Vl))
def skeleton (Q : Quadrature d m) {K2 : PhiConst2} (p : Par) (x : Instc d)
    (A : InstA m K2 x.P x.t) (r : Aux m p x A) : Output Q p x :=
  modelA4 (Qd := Q) A p x.Dr x.n x.s x.T (fun _ _ _ => ⟨fun _ => none,fun _ _ _ => none⟩) r
abbrev QInstr (Q : Quadrature d m) (p : Par) (x : Instc d) (M : Output Q p x) :=
  Word d x.t → (Fin x.t → Fin m) → M.base.ΦHid → M.base.Hd →
    (Fin x.t → Fin 8 → ReqLab (cutL p.CQ x.n x.s) d) → RPol
def patch (Q : Quadrature d m) (p : Par) (x : Instc d) (M : Output Q p x)
    (val : QInstr Q p x M) : Output Q p x :=
  { M with base := { M.base with
    Qb := val
    succ := fun w ρ η h j => M.base.succ w ρ η h (Fin.rev j)
    hitb := fun w ρ η h j y => ∃ i, firstPiece (List.ofFn (y i).2) ≠ [] ∧
      M.base.succ w ρ η h (Fin.rev j) i (firstPiece (List.ofFn (y i).2)) ∧
      ∀ s ∈ (List.ofFn (y i).2).splitOn (Fin.last (d+1)), s ≠ [] →
        M.base.succ w ρ η h (Fin.rev j) i s } }
structure Books (hd : 2 ≤ d) (Q : Quadrature d m) (b : More d m) (p : Par) (x : Instc d) where
  src : Finset (Source d x.t)
  initial : Finset ℕ → Source d x.t → List (Item d)
  replay : Finset ℕ → Finset (List (History d x.t))
  keys : Finset (History d x.t)
  encode : History d x.t → IRec2 d
  decode : IRec2 d → Option (History d x.t)
  bracket : Pt d m x.t → Finset x.V → Source d x.t → ℂ
  historyVal : Pt d m x.t → Finset x.V → History d x.t → ℂ
  roles : History d x.t → List (ℕ × Fin d)
  shifts : History d x.t → List (ℕ × ℕ × Option ℕ)
  rep : let A := (family hd Q b p x).instA p x
        Word d x.t → StopsDat A.K A.X.toV2 → AtomA A → RowRep x.V d x.t b.CD.rc.co b.CD.rc.nR
  ES : Event x.V (St13 ((family hd Q b p x).instA p x)) d x.t
  r : Aux m p x ((family hd Q b p x).instA p x)
  v : QInstr Q p x (skeleton Q p x ((family hd Q b p x).instA p x) r)
  out : Output Q p x := patch Q p x (skeleton Q p x ((family hd Q b p x).instA p x) r) v
  π : Word d x.t → Equiv.Perm out.base.Hd
  issues : Pt d m x.t → out.base.ΦHid → out.base.Hd → List (Issue x.V d x.t)
  codec : Issue x.V d x.t → Code d
  logical : Pt d m x.t → out.base.ΦHid →
    Finset (Finset out.base.Piece × Finset out.base.Name)
abbrev Producer (hd : 2 ≤ d) (Q : Quadrature d m) (b : More d m) :=
  (p : Par) → (x : Instc d) → Books hd Q b p x
variable (hd : 2 ≤ d) (Q : Quadrature d m) (b : More d m) (p : Par) (x : Instc d)
  (j : Books hd Q b p x)
def Syntax : Prop :=
  let A := (family hd Q b p x).instA p x
  j.out = patch Q p x (skeleton Q p x A j.r) j.v ∧
  A.Hc = cutL p.CH x.n x.s ∧ A.K.Ok ∧
  ConcreteA4.UnivNF4 A.K x.t A.Gn ∧
  j.keys.image j.encode = univ4 A.K A.Gn x.t ∧
  ∀ h ∈ j.keys, j.decode (j.encode h) = some h ∧
    let I := j.encode h
    I.base.udeg = h.udeg ∧ I.base.lCont = h.cont ∧
    1 ≤ I.base.cost A.K.toV1 ∧
    h.trace.length ≤ b.c * I.base.cost A.K.toV1 ∧
    (siteSet x.t (I.base.supp A.K.toV1)).card ≤ b.c * I.base.cost A.K.toV1
def Bundle : Prop :=
  let A := (family hd Q b p x).instA p x
  RD4V4.ImpSplitOK A.K x.P A.X A.Gn A.Vl A.Ci ∧
  RD4V4.ImpFacLocal A.K x.P A.X A.Gn A.Vl ∧
  CiPCent4 A.K x.P A.X A.Gn A.Vl (cutL p.CH x.n x.s) Q A.Ci ∧
  (∀ (w : Word d x.t) (ρ : Fin x.t → Fin m), (x.P.bareRun w).isSome = true →
    SCB25.Z12CodeAtBare4 A.K x.P A.X.toV2 (A.Vl.toVals2 x.P.G) (w,ρ) (univ4 A.K A.Gn x.t)) ∧
  CertVanishV4 A.K x.P A.X A.Gn A.Vl A.certEv
def mon (u : Fin 3 → ℂ) (a : Multi) := u 0 ^ a.1 * u 1 ^ a.2.1 * u 2 ^ a.2.2
def Grouped : Prop :=
  ∀ (w : Word d x.t) (ρ : Fin x.t → Fin m), x.P.live w → ∀ u : Fin 3 → ℂ,
    (∀ σ ∈ indepSets x.P.G x.P.S,
      SC.KID.cPolAt x.P Q p.R w ρ u σ =
      ∑ a ∈ j.src, mon u a.udeg * j.bracket (w,ρ) σ a) ∧
    (∑ σ ∈ indepSets x.P.G x.P.S, (gibbsW x.P σ : ℂ) *
      ∑ a ∈ j.src, mon u a.udeg * j.bracket (w,ρ) σ a) =
    ∑ σ ∈ indepSets x.P.G x.P.S, (gibbsW x.P σ : ℂ) *
      ∑ hs ∈ j.replay (geom x w),
        (hs.map fun h => mon u h.udeg * j.historyVal (w,ρ) σ h).prod
def Rows : Prop :=
  let A := (family hd Q b p x).instA p x
  let rc := b.CD.rc
  let D := ConcreteD.Adv.ofStatic A rc.Cm rc.Cp j.rep
  D.WDom x.P (sp13 A) (env13 A)
    (fun w η s m => (A.Vl.toVals2 x.P.G).Wenv w (Hid2.drop A.K A.X.toV2 η.1) s m) ∧
  D.BDom x.P (sp13 A) (env13 A)
    (fun w η i y => (A.Vl.toVals2 x.P.G).Bsl w (Hid2.drop A.K A.X.toV2 η.1) i y) ∧
  D.N16 x.P ∧ D.WCover x.P 1 ∧ D.BCover x.P 1 0 (Probe2A5.zWord x.P b.CD.Z13) ∧
  (∀ w, (x.P.bareRun w).isSome → ∀ dat a, RepOK4 (P := x.P) rc w (j.rep w dat a)) ∧
  (∀ w, (x.P.bareRun w).isSome → ∀ dat a,
    PerLevelN15 (P := x.P) rc.C15 rc.κ w (j.rep w dat a) rc.Cm rc.Cp) ∧
  (∀ w, (x.P.bareRun w).isSome → ∀ dat a, PerLevelN18 x.P rc.C15 w (j.rep w dat a))
def Rep : Prop :=
  let F := famCA1 (Qd := Q) hd (selected b p x) b.CD
  RD12L.RepAll j.out.base (F.CW p.ε) (F.ηW p.ε) (F.Cpr p.ε) (F.CU p.ε) (F.ε₁ p.ε)
    (F.εA p.ε) (F.Ctag p.ε) (F.εZ p.ε) (F.Cside p.ε) (F.p12 p.ε)
def Expand : Prop :=
  let A := (family hd Q b p x).instA p x
  ∀ (w : Word d x.t) (ρ : Fin x.t → Fin m), x.P.live w →
    (∃ pn : SC.KID.KIDPin A.K A.X A.Tag,
      SC.KID.CoverOK4 A.K x.P A.X A.Gn A.Vl (SCB25.piBare x.P) w ρ pn) ∧
    ∀ u : Fin 3 → ℂ,
      (mkIn4Pi A.K x.P A.X A.Gn A.Vl (SCB25.piBare x.P)).phi A.K x.t 1 (w,ρ) u 1 1 =
        evalC3 (u 0) (u 1) (u 2) (Cpoly x.P Q p.R x.t w ρ)
def Charges : Prop :=
  let A := (family hd Q b p x).instA p x
  let c := b.CD.k7
  RD14L.StatMeas (sp13 A) (env13 A) j.ES ∧
  RD14L.StatN18 x.P (Probe2A5.zWord x.P c.Z14) c.C18 (μ14 A) j.ES ∧
  (∀ w σ τ, (1,1) ∈ j.ES w σ τ ∧ (2*x.t+1,1) ∈ j.ES w σ τ) ∧
  (∀ w ρ η, j.logical (w,ρ) η = j.out.base.issued w ρ η) ∧
  let M := patch Q p x (skeleton Q p x A j.r) j.v
  RD14L.R10Inputs (M.base.toReqSys p.ξ) x.P (Probe2A5.zWord x.P c.Z14)
    c.Cs14 c.Ch14 c.Dn14 c.Cg14 c.C18 (sp13 A) (env13 A) (μ14 A)
    (EGD x.P c.Ch14 (cutL p.CQ x.n x.s)) j.ES
def Price (ε : ℝ) (b : More d m) : Prop :=
  b.K.Ok ∧ 1 ≤ b.c ∧ 3 ≤ b.CD.rc.Cm ∧ 3 ≤ b.CD.rc.Cp ∧
  SCTransport.IsPathCost d b.CD.rc.Z₃ ∧ 0 ≤ b.CD.rc.mult ∧ 0 < b.CD.rc.C15 ∧
  0 < b.CD.rc.κ ∧ 1 ≤ b.CD.rc.co ∧
  ∀ N, let F := famCA1 (Qd := Q) hd (external (b.slots N)) b.CD
       F.K2.Ok ∧ F.K2.g = (b.slots 0).C.K2N.g ∧ F.K2.Caux = b.K.Caux ∧
       F.Src.Ok d ∧ F.Src = (b.slots 0).D.Src ∧ F.rad = (b.slots 0).D.rad ∧ RD12ConstOK4 F ε
def EndFields (ε : ℝ) : Prop :=
  PacketHyps hd j.out j.π b.K ε p.ξ p.Ccap x.Dr p.rb p.bexp x.n x.s x.T p.R
def Spec (ε : ℝ) (J : Producer hd Q b) : Prop :=
  Price hd Q ε b ∧
  ∀ p x, allowed ε b p x →
    let j := J p x
    Syntax hd Q b p x j ∧ Bundle hd Q b p x ∧ Rows hd Q b p x j ∧ Rep hd Q b p x j ∧
    Grouped hd Q b p x j ∧ Expand hd Q b p x ∧ Charges hd Q b p x j ∧ EndFields hd Q b p x j ε
def Produce : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ b : More d m, ∃ J : Producer hd Q b, Spec hd Q b ε J
theorem exportP (h : Produce hd Q) : HReadP d hd Q := by
  refine ⟨1, fun R hR => ⟨97, fun rb hrb => ⟨2*rb+2, fun bexp hb ε hε => ?_⟩⟩⟩
  obtain ⟨B,J,hB,hJ⟩ := h ε hε
  refine ⟨B.K,hB.1,?_⟩
  intro ξ κ c B' CH CQ Ccap r₁ had hCH hCQ V iV dV P Dp n t s T hs hs' hn ha hD hT ht
  let p : Par := ⟨R,rb,bexp,ε,ξ,κ,c,B',CH,CQ,Ccap,r₁⟩
  let x : Instc d := ⟨V,P,Dp,n,t,s,T⟩
  exact ⟨(J p x).out, (J p x).π, (hJ p x
    ⟨hR,hrb,hb,rfl,had,hCH,hCQ,hs,hs',hn,ha,hD,hT,ht⟩).2.2.2.2.2.2.2⟩
#print axioms exportP
end CritFPTAS.CA1B
end

-- B/Cap.lean
noncomputable section
namespace CritFPTAS.CA1B
open Finset MeasureTheory AH ReadoutAsm ReadoutAsm4 ShortShared4
set_option maxHeartbeats 2200000
theorem legal {d : ℕ} (hd : 2 ≤ d) (K : RDConst) (rb : ℕ) :
    ReadoutAdm d K rb (1/2) (1/2) (1/2) (2*(d+2)) 1 ((K.Creq : ℝ)+1)
      ((K.Caux : ℝ)+1) (rb+2+K.Cball) ∧ 1 ≤ (1:ℝ) ∧ 1 ≤ (K.Creq : ℝ)+1 := by
  have h : (2:ℚ) ≤ d := by exact_mod_cast hd
  unfold ReadoutAdm
  simp only [mul_one]
  exact ⟨⟨by norm_num,by norm_num,⟨by norm_num,by norm_num⟩,
    ⟨by norm_num,by linarith⟩,le_rfl,zero_le_one,by linarith,le_rfl,le_rfl⟩,
    le_rfl,by linarith [Nat.cast_nonneg (α := ℝ) K.Creq]⟩
theorem ceil_budget {CH CQ s : ℝ} {n A : ℕ}
    (hs : 0 < s) (hs' : s < 1/2) (hh : 1 ≤ CH) (hq : (2*(A:ℝ))*CH ≤ CQ) :
    A * cutL CH n s ≤ cutL CQ n s := by
  have hL := AH.one_le_scaleL (n := n) hs hs'
  have hL' : 0 ≤ scaleL n s := by linarith
  have h0 : 1 ≤ CH * scaleL n s := one_le_mul_of_one_le_of_one_le hh hL
  have h1 : (cutL CH n s : ℝ) ≤ 2*(CH*scaleL n s) := by
    unfold cutL
    linarith [Nat.ceil_lt_add_one (show 0 ≤ CH*scaleL n s by linarith)]
  have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) A)
  have h3 : (A:ℝ) * (cutL CH n s : ℝ) ≤ (cutL CQ n s : ℝ) := by
    have h4 : CQ * scaleL n s ≤ (cutL CQ n s : ℝ) := Nat.le_ceil _
    linarith only [h2, mul_le_mul_of_nonneg_right hq hL', h4]
  exact_mod_cast h3
theorem pairAux (a b c : ℚ) :
    ((a+b+c)+(a-b-c))/2 = a ∧ ((a+b+c)-(a-b-c))/2 = b+c := by constructor <;> ring
theorem paired {d : ℕ} (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m)
    (hI2 : I2Hypq d Qd) (hV9 : V9Hypq d hd) (H_chain : SCV6.ChainR4R5Hyp d Qd)
    (bridge : PosBridge) (h : Produce hd Qd) : ApproxHypTq d hd := by
  obtain ⟨cZ, CZ, hcZ, hV6⟩ := SCV6.scv6_strong hd Qd (SCSparse.sparse_Fw_cond hd) (SCInterp.N.exc_count hd)
    (Comp2.s17 hd) H_chain
  obtain ⟨R_rd, hRd⟩ := exportP hd Qd h
  refine m1_approxHypTq_paired d hd Qd hI2 hV9 ⟨cZ,CZ,hcZ,fun δ hδ => ?_⟩
  obtain ⟨R₀, _, hR⟩ := hV6 δ hδ
  exact ⟨max R₀ R_rd, hR _ (le_max_left _ _), coefReadq_of_coefReadOn_card d hd Qd _
    (ShortShared4.N.coefReadT0_proof d hd Qd _ admCard
      (bridge d hd Qd _ admCard (hRd _ (le_max_right _ _))))⟩
theorem liveP {d : ℕ} (hd : 2 ≤ d) {m : ℕ} (Qd : AH.Quadrature d m)
    (H_rest : SCClkSib.SibRestNodeStmt d) (bridge : PosBridge) (h : Produce hd Qd) :
    ∃ (r : ℕ) (tab : LocalTable d r) (tabsF : TableCon d) (c : AlgConsts)
      (contactInt : ContactIntProcT d) (compress : CompressProcT d),
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (nbl : V → List V) (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) (hnodup : ∀ v, (nbl v).Nodup)
        (hdeg : ∀ v, (nbl v).length ≤ d + 1) (order : List V), (∀ v, v ∈ order) → order.Nodup →
        ∀ ε : ℚ, 0 < ε → ε ≤ 1 →
        |((fptasEstT c tabsF (dampRound (d := d)) compress (LOT.linOracleMin (d := d)) contactInt
            G nbl hnbl hnodup hdeg order ε : ℚ) : ℝ) / Z G (lamc d) Finset.univ - 1| ≤ ε :=
  proposition_accuracy_of_approxHypTq_all hd
    (paired hd Qd (Comp2.i2Hypq_of_c3 hd Qd (Comp2.c3_of_sibRest hd H_rest))
      (Comp2.v9Hypq_of_c40 hd (Comp2.c40cost_of_sibRest hd H_rest))
      (Comp2.chainR4R5_of_c3 hd Qd (Comp2.c3_of_sibRest hd H_rest)) bridge h)
#print axioms legal
#print axioms ceil_budget
#print axioms liveP
end CritFPTAS.CA1B
end
