import CritFPTAS.CA1V2_P8_Block
import CritFPTAS.CA1V2_P8_Layout
import CritFPTAS.SCProjFinal

/-!
# CA-1 v2, P8. Uniform holomorphy under stopping
Iterate the block contraction on the surviving roots, including the
artificial override on a K4 route (shortening.md:40–70).
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P8
open SC.Proj SCShort Probe2Layout Probe2Layout.PTree SCAng
set_option maxHeartbeats 1400000
variable {n L b : ℕ}
local notation "D" => ((n+1 : ℕ) : ℝ)

private lemma live_sand (hd : 2 ≤ n+1) {p : ℝ} (hp : p ∈ sandI (n+1) 1) : Live p := by
  have hl : Live (fwd (n+1) 0) := by
    simpa [psiK,fwd] using live_psi hd (fun _ => 0) (by intro i; norm_num)
  simp only [sandI, Function.iterate_one, Nat.sub_self, Function.iterate_zero,
    id_eq,Set.uIcc, min_eq_right hl.1,max_eq_left hl.1, Set.mem_Icc] at hp
  exact ⟨hp.1,hp.2.trans hl.2⟩

def Active (ov : Option (Pos n × ℝ)) (r : Pos n) :=
  ∀ a pa, ov = some (a,pa) → ¬ (a <+: r)

private lemma active_iff {ov : Option (Pos n × ℝ)} {r : Pos n} :
    Active ov r ↔ NotBelowOv ov r ∧ Layout.Apart ov r := by
  constructor
  · intro h
    exact ⟨fun a p he h' => h a p he h'.1, fun a p he ha =>
      h a p he (by rw [ha])⟩
  · rintro ⟨h1,h2⟩ a p he hp
    exact h1 a p he ⟨hp,(h2 a p he).symm⟩

variable (B : Budget n) (l : ℝ) (hr : B.R = ((n+1 : ℕ) : ℝ) ^ (1-l)) (hL : 1 ≤ L) (hb : 2 ≤ b)
  (hc : 2*((n+1 : ℕ) : ℝ)^L ≤ B.C^2) (T : PTree n) (W θ : Pos n → ℝ)
  (st σ : Pos n → Bool) (ov : Option (Pos n × ℝ))
local notation "f" => stoppedFn L b T W θ
local notation "S" => stopSet L b T W θ
local notation "F" => z4f L b T f st ov σ
local notation "X" => tf (promAt T st) σ ov

variable (hs : ∀ v, isRegOf L b T (stoppedFn L b T W θ) v = true →
    energy l (stopSet L b T W θ) v ≤ 2)
  (ho : OvOK L b T (stoppedFn L b T W θ) ov) {w : ℂ} {t : ℝ} (hw : Close B w t)

include hL ho in
private lemma active_nil : Active ov [] := by
  intro a p he ha
  obtain ⟨_,m,hm,hlen,_⟩ := ho a p he
  have := ha.length_le
  have hl : 1 ≤ m * L := Nat.mul_pos hm hL
  simp only [List.length_nil] at this
  omega

include hr hL hb hc hs ho hw in
private lemma descend :
    ∀ v, isRegOf L b T f v = true → Active ov v →
      Near B w (energy l S v) (X v) (fun z => F z v) ∧
      Coefficients w L (fun z s => F z (v++s)) := by
  have aux : ∀ k : ℕ, ∀ v : Pos n, T.mx-v.length ≤ k →
      isRegOf L b T f v = true → Active ov v →
      Near B w (energy l S v) (X v) (fun z => F z v) ∧
      Coefficients w L (fun z s => F z (v++s)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro v hv hg ha
      obtain ⟨hn,he⟩ := active_iff.mp ha
      obtain ⟨_,hx,hf,hd⟩ := Layout.shell B.hd hL hb T W θ st σ ov ho v hg hn he
      have hm : energy l S v * D^L ≤ B.C^2 :=
        (mul_le_mul_of_nonneg_right (hs v hg) (by positivity)).trans hc
      have hi (s : Pos n) (hsl : s.length=L) :
          Near B w (energy l S (v++s)) (X (v++s)) (fun z => F z (v++s)) := by
        obtain ⟨hnb,hcase⟩ := hd s hsl
        rcases hcase with ⟨hreg,hne⟩|⟨h0,y,hy,hc',hy'⟩
        · have hlen := (Layout.shell B.hd hL hb T W θ st σ ov ho _ hreg hnb hne).1
          have hlt : T.mx - (v++s).length < k := by
            rw [List.length_append,hsl] at hlen ⊢
            omega
          exact (ih _ hlt _ le_rfl hreg (active_iff.mpr ⟨hnb,hne⟩)).1
        · rw [funext hc']
          have hx' := live_sand B.hd h0
          have hy0 := live_sand B.hd hy
          rcases hy' with rfl|hy'
          · exact fixed B (energy_nn _ _ _) hx'
          · refine ⟨y,hx',hy0,?_,analyticAt_const,?_⟩
            · have hu := energy_stop l S hy'
              nlinarith [hy0.ang.1,hy0.ang.2,hx'.ang.1,hx'.ang.2]
            · rw [sub_self,norm_zero,one_mul]
              exact mul_nonneg (mul_nonneg B.hs.le (Real.sqrt_nonneg _)) (scale_nn B hy0)
      have hp := regular B l S hr hw hL v (fun s => X (v++s))
        (fun z s => F z (v++s)) hm hi
      rw [funext hf,hx]
      exact hp
  exact fun v => aux _ v le_rfl

include hr hL hb hc hs ho hw in
private lemma root :
    AnalyticAt ℂ (fun z => F z []) w := by
  by_cases hg : isRegOf L b T f [] = true
  · exact (descend B l hr hL hb hc T W θ st σ ov hs ho hw [] hg
      (active_nil hL T W θ ov ho)).1.choose_spec.hol
  · cases ov with
    | none =>
      simp only [z4f,z4fAux,hg,Bool.false_eq_true,if_false]
      exact analyticAt_const
    | some ap =>
      rcases ap with ⟨a,p⟩
      simp only [z4f,z4fAux,hg,Bool.false_eq_true,if_false]
      split <;> exact analyticAt_const

include hr hL hb hc hs ho hw in
private lemma routeA (a : Bool) (r s : Pos n) (hg : isRegOf L b T f r)
    (ha : Active ov r) :
    AnalyticAt ℂ (fun z => z4bA L b T f st ov a σ z r s) w := by
  unfold z4bA
  split
  · exact analyticAt_const
  · exact (descend B l hr hL hb hc T W θ st σ ov hs ho hw r hg ha).2.1 _ _


include hr hL hb hc hs ho hw in
private lemma routeC (a : Bool) (z : Pos n) :
    AnalyticAt ℂ (fun u => z4C L b T f st ov a σ u z) w := by
  have hrec (k : ℕ) (r : Pos n) (ha : Active ov r) :
      AnalyticAt ℂ (fun u => z4expC L b T f st ov a σ u k r z) w := by
    induction k generalizing r with
    | zero => simp only [z4expC]; exact analyticAt_const
    | succ k ih =>
      simp only [z4expC]
      split_ifs with hrz hg hlt he
      · unfold z4bC
        split
        · exact analyticAt_const
        · exact (descend B l hr hL hb hc T W θ st σ ov hs ho hw r hg ha).2.2 _ _
      · exact analyticAt_const
      · refine (routeA B l hr hL hb hc T W θ st σ ov hs ho hw a r _ hg ha).mul (ih _ ?_)
        let r' := z.take (r.length+L)
        have heq : r' = r ++ r'.drop r.length := by
          have h1 := (List.take_append_drop r.length r').symm
          have h2 : r'.take r.length = r := by
            rw [List.take_take, min_eq_left (Nat.le_add_right _ _)]
            exact (List.prefix_iff_eq_take.mp hrz).symm
          rwa [h2] at h1
        have hdlen : (r'.drop r.length).length = L := by
          simp only [r',List.length_drop,List.length_take]
          omega
        obtain ⟨hn,hne⟩ := active_iff.mp ha
        have hnb : NotBelowOv ov r' := by
          rw [heq]
          exact ((Layout.shell B.hd hL hb T W θ st σ ov ho r hg hn hne).2.2.2
            _ hdlen).1
        intro p q hp hpre
        exact hnb p q hp ⟨hpre,fun e => he (by simp [hp,e,r'])⟩
      · exact analyticAt_const
      · exact analyticAt_const
  unfold z4C
  split
  · exact hrec _ [] (active_nil hL T W θ ov ho)
  · exact analyticAt_const

include hr hL hb hc hs hw in
private lemma routeQ (a : Bool) (r₀ : Pos n) (p : ℝ)
    (hov : OvOK L b T f (some (r₀,p))) :
    AnalyticAt ℂ (fun u => z4Q L b T f st (some (r₀,p)) a σ u r₀) w := by
  unfold z4Q
  generalize r₀.length + 1 = k
  generalize ([] : Pos n) = r
  induction k generalizing r with
  | zero => simp only [z4expQ]; exact analyticAt_const
  | succ k ih =>
    simp only [z4expQ]
    split_ifs with he hg
    · exact analyticAt_const
    · have ha : Active (some (r₀,p)) r := by
        intro x y hx hpre
        cases hx
        exact he (hg.1.eq_of_length (le_antisymm hg.1.length_le hpre.length_le))
      exact (routeA B l hr hL hb hc T W θ st σ _ hs hov hw a r _ hg.2.1 ha).mul (ih _)
    · exact analyticAt_const

include hr hL hb hc hs hw in
theorem tree_analytic (buf : ℕ) (ω : ℝ) (J : ℕ → Fin (n+1)) :
    AnalyticAt ℂ (z4DO_f L b T f st σ) w ∧ ∀ a : Bool,
    (∀ g z, AnalyticAt ℂ (fun u => z4K L b buf ω g T J f st a σ u z) w) ∧
    (∀ g, AnalyticAt ℂ (z4U L b buf ω g T J f st a σ) w) := by
  have hn : OvOK L b T f none := by intro _ _ he; cases he
  have hroot := root B l hr hL hb hc T W θ st σ none hs hn hw
  have hcase (g : ℕ)
      (hg : SC.Phi.K4.k4case2 L b buf ω g T J (fun p => f p = true) = .c) :
      OvOK L b T f (some (k4a L buf ω g J,pN n)) := by
    intro x p hx
    cases hx
    exact ⟨rfl,k4c_reach hL hg⟩
  refine ⟨hroot.sub analyticAt_const, fun a => ⟨?_,?_⟩⟩
  · intro g z
    have h := routeC B l hr hL hb hc T W θ st σ none hs hn hw a z
    cases g with
    | none => exact h
    | some g =>
      simp only [z4K]
      cases hg : SC.Phi.K4.k4case2 L b buf ω g T J (fun p => f p = true) with
      | a => exact analyticAt_const
      | b | d => exact h
      | c => exact routeC B l hr hL hb hc T W θ st σ _ hs (hcase g hg) hw a z
  · intro g
    change AnalyticAt ℂ (fun u => z4U L b buf ω g T J f st a σ u) w
    unfold z4U
    cases hg : SC.Phi.K4.k4case2 L b buf ω g T J (fun p => f p = true) with
    | a => exact (hroot.mul analyticAt_const).sub analyticAt_const
    | b | d => exact analyticAt_const
    | c =>
      have h' := root B l hr hL hb hc T W θ st σ _ hs (hcase g hg) hw
      have hq := routeQ B l hr hL hb hc T W θ st σ hs hw a _ _ (hcase g hg)
      exact ((hroot.sub h').mul analyticAt_const).add (hq.mul analyticAt_const)

end CritFPTAS.CA1V2J.P8
end
