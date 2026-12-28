import CritFPTAS.CA1V2_P15_Agreement
import CritFPTAS.CA1V2_P15_Labels
import CritFPTAS.CA1V2_P15_Window

/-!
# CA-1 v2, P15. The chosen depth window for the marked rows

Use WIN for the structural clauses at the proved admissibility constant.
For the depth lower bound use WIN on the original site at D0's constant.
A mark at depth k contributes at least d^(-2k) to W. Thus the cuts
agree through half the current level, more than enough to transport
the lower bound even after a single promotion.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P15.Labels
open Finset ConcreteD SCLevels SCLevelsN1518 SC.Phi ReadoutAsm SCTransport CA2 AH
open scoped Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
variable {d : ℕ}

section
variable {V : Type} {T U : SCCutsPre.Cut V d} {j r : ℕ}

private theorem before_pin (h : truncCut T j = truncCut U j) {γ : Wd d} (hγ : γ.length < j) :
    γ ∈ T.P ↔ γ ∈ U.P := by
  have he : γ ∈ (truncCut T j).P ↔ γ ∈ (truncCut U j).P := by rw [h]
  simpa only [truncCut,mem_union,mem_filter,hγ.le,hγ.ne,and_true,and_false,or_false] using he

private theorem before_parent (h : truncCut T j = truncCut U j) (pm : V → V → Bool)
    {γ : Wd d} (hγ : γ.length+1 < j) :
    γ ∈ promPar T pm ↔ γ ∈ promPar U pm := by
  have he : T.lab = U.lab := by
    have he := congrArg SCCutsPre.Cut.lab h
    exact he
  simp only [promPar,mem_image,mem_filter,he]
  apply exists_congr
  intro δ
  by_cases hd : δ.dropLast = γ
  · have hl := congrArg List.length hd
    rw [List.length_dropLast] at hl
    rw [before_pin h (γ := δ) (by omega)]
  · simp only [hd,and_false]

private theorem before_prom (h : truncCut T j = truncCut U j) (pm : V → V → Bool)
    {γ : Wd d} (hγ : γ.length+1 < j) :
    γ ∈ (promCut T pm).P → γ ∈ (promCut U pm).P := by
  simp only [promCut,mem_union,mem_filter]
  rintro (⟨h₁,h₂⟩|⟨h₁,h₂⟩)
  · left
    refine ⟨(before_pin h (by omega : γ.length < j)).mp h₁,fun q hq hp =>
      h₂ q ((before_parent h pm ((Nat.add_le_add_right hp.length_le 1).trans_lt hγ)).mpr hq) hp⟩
  · right
    refine ⟨(before_parent h pm hγ).mp h₁,fun q hq hp =>
      h₂ q ((before_parent h pm ((Nat.add_le_add_right hp.length_le 1).trans_lt hγ)).mpr hq) hp⟩

private theorem sub_nil (A : SCCutsPre.Cut V d) : subCut A [] = A := by
  have h (s : Finset (Wd d)) :
      (s.filter (fun γ => [] <+: γ)).image (fun γ => γ.drop 0) = s := by simp
  exact congrArg₂ (fun s p => SCCutsPre.Cut.mk (d := d) s p A.lab) (h _) (h _)

private theorem before_tree (h : truncCut T j = truncCut U j) (hr : j ≤ r) :
    truncCut (treeU T [] r) j = truncCut (treeU U [] r) j := by
  have e (A : SCCutsPre.Cut V d) : truncCut (treeU A [] r) j = truncCut A j := by
    rw [treeU,sub_nil]
    have hs : (truncCut (truncCut A r) j).S = (truncCut A j).S := by
      ext γ
      simp only [truncCut,mem_filter]
      grind
    have hp : (truncCut (truncCut A r) j).P = (truncCut A j).P := by
      ext γ
      simp only [truncCut,mem_union,mem_filter]
      grind
    exact congrArg₂ (fun s p => SCCutsPre.Cut.mk (d := d) s p A.lab) hs hp
  rw [e,e,h]

private theorem upgrade {l : ℕ} {A B : SCCutsPre.Cut V d} {a b c e : ℝ}
    (ha : a ≤ l / 4) (hl : 20 ≤ l)
    (he : ∀ γ ∈ A.P, γ.length+1 < l/2 → γ ∈ B.P)
    (hx : LeafWin A b c) (hy : LeafWin B a e) : LeafWin A a c := by
  refine ⟨fun γ hγ => ⟨?_,(hx.1 γ hγ).2⟩,hx.2⟩
  by_cases h : γ.length+1 < l/2
  · exact (hy.1 γ (he γ hγ h)).1
  · apply ha.trans
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 4)]
    exact_mod_cast (by omega : l ≤ γ.length * 4)

end

variable (hd : 2 ≤ d) (x : Instc d) (w : Word d x.t) (L : Plan d)
    (s : D6.Status x) (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
local notation "rp" => D6.auxiliary x w L s
local notation "bb" => bbOf x.P w
local notation "P₀" => D0.geometry hd

include hd in
private theorem depth_le {W : ℝ} {k : ℕ} (hw : ((d:ℝ)⁻¹)^k ≤ W) : rIdx d W ≤ k := by
  have hpos : 0 < W := lt_of_lt_of_le (by positivity) hw
  apply Nat.ceil_le.mpr
  have hd' : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  calc
    _ ≤ Real.logb d (1 / (((d:ℝ)⁻¹)^k)) := Real.logb_le_logb_of_le hd' (by positivity)
      (one_div_le_one_div_of_le (by positivity) hw)
    _ = (k : ℝ) := by rw [one_div,inv_pow,inv_inv,Real.logb_pow,Real.logb_self_eq_one hd'] ; simp

include ht hw in
private theorem half_eq (l : ℕ) (hl : 20 ≤ l) (i : D6.Index d x.t)
    (hi : i ∈ rowsL (rp)) (hr : l < (rp).F.R i) :
    truncCut ((rp).F.T i) (l/2) =
      truncCut ((D6.graphFrame x s).T (site hd x w i)) (l/2) := by
  have hn : D6.weight x w i (D6.book x w i) ≠ 1 := of_decide_eq_false (mem_filter.mp hi).2
  obtain ⟨a,v,ha,hv,hjv⟩ := chosen_slot x w i hn
  have hk : key hd x w i = a := by simp [key,ha]
  have he : D6.center x (D6.site x w a) = v := by
    simp only [D6.center,D6.site,Contact.slot x w hv,Option.getD_some]
  change l < rIdx d (D6.weight x w i (D6.book x w i)) at hr
  change truncCut (D6.cut x w i (D6.book x w i)) _ = truncCut
    (D6.forward x (D6.vertex x w (key hd x w i).1)
      (D6.center x (D6.site x w (key hd x w i)))) _
  rw [hk,he]
  rw [ha] at hr hn ⊢
  have htree : D6.tree x w a = D6.forward x (D6.vertex x w a.1) v := by
    simp only [D6.tree,hv]
  cases i with
  | inr q => simp only [D6.cut,if_neg hn,htree]
  | inl p =>
    let i : D6.Index d x.t := .inl p
    have hT := forward hd x _ _ (chosen_adj x ht w hw a v hv hjv).1
    simp only [D6.cut,if_neg hn]
    rw [← htree] at hT ⊢
    refine early_cut (by omega) hT.cut hT.bal (by omega) (le_trans (by omega) hr.le) ?_
    intro γ hγ hlen hm
    obtain ⟨δ,hδ,he⟩ := mem_image.mp hm
    obtain ⟨hδ,hcmp⟩ := mem_filter.mp hδ
    cases hT.cut.inj hδ hγ he
    apply hr.not_ge
    apply le_trans (depth_le hd (k := 2*γ.length) _) (by omega)
    simp only [D6.weight,hv]
    refine le_min (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀
      (by exact_mod_cast (by omega : 1 ≤ d)))) ?_
    apply le_add_of_nonneg_of_le (V0c_nonneg x.P.GS hd x.P.GS_degree_le v)
    unfold D6.markSum
    exact le_trans (le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.mpr hcmp))
      (single_le_sum (f := fun δ => (D6.comparisons x w (.inl p) a δ : ℝ) * ((d:ℝ)⁻¹)^(2*δ.length))
        (fun _ _ => by positivity) hγ)


private theorem correspond {V ι κ : Type} (F : LvRows V d ι) (G : LvRows V d κ)
    (i : ι) (b : κ) (l : ℕ)
    (hi : F.y i = []) (hb : G.y b = []) (hp : F.pm i = G.pm b)
    (h : truncCut (F.T i) (l/2) = truncCut (G.T b) (l/2)) (k : Fin 3) :
    (∀ γ ∈ (rowPair F l (i,k)).1.P, γ.length+1 < l/2 → γ ∈ (rowPair G l (b,k)).1.P) ∧
    (∀ γ ∈ (rowPair F l (i,k)).2.P, γ.length+1 < l/2 → γ ∈ (rowPair G l (b,k)).2.P) := by
  have h₀ := before_tree h (r := l) (by omega)
  have h₁ := before_tree h (r := l+1) (by omega)
  have hu {A B : SCCutsPre.Cut V d} (he : truncCut A (l/2) = truncCut B (l/2)) :
      ∀ γ ∈ A.P, γ.length+1 < l/2 → γ ∈ B.P :=
    fun γ hγ hl => (before_pin he (by omega : γ.length < l/2)).mp hγ
  have hp' {A B : SCCutsPre.Cut V d} (he : truncCut A (l/2) = truncCut B (l/2)) :
      ∀ γ ∈ (promCut A (G.pm b)).P, γ.length+1 < l/2 → γ ∈ (promCut B (G.pm b)).P :=
    fun γ hγ hl => before_prom he _ hl hγ
  fin_cases k <;> simp [rowPair,hi,hb,treeP,hp]
  · exact ⟨hp' h₀,hu h₀⟩
  · exact ⟨hu h₀,hu h₁⟩
  · exact ⟨hp' h₁,hu h₁⟩

include ht hw in
theorem short_pair (l : ℕ) (hl : D0.firstTest hd ≤ l) (i : D6.Index d x.t)
    (hi : i ∈ rowsL (rp)) (hr : l < (rp).F.R i) (k : Fin 3) :
    TreePairOK x.P.GS d (P₀).K (P₀).ct (P₀).C0 (P₀).C1 l ((rp).F.apre bb i)
      (rowPair (rp).F l (i,k)).1 (rowPair (rp).F l (i,k)).2 := by
  have hl20 : 20 ≤ l := by unfold D0.firstTest at hl; omega
  have hrow := (Certs.initial hd x ht w hw L s i hi).1
  have hset := SCLevels.N.win hd 4 (Certs.markC hd) 4 3 le_rfl (by decide)
  have hmarked := (hset.choose_spec.2 x.V x.P.GS x.P.GS_degree_le bb x.t
    (bbOf_isBackbone x.P w hw) (rp).F 1 l i hrow (by omega) hr k).2.1
  let b := site hd x w i
  let G := D6.graphFrame x s
  have hadj : x.P.GS.Adj b.1 (D6.center x b) := by
    obtain ⟨_,_,hb,hu,_⟩ := facts hd x w L s ht hw i hi
    unfold b; rw [hb,hu]; exact hrow.adj
  have hv : IsBackbone x.P.GS (fun _ => b.1) 0 :=
    ⟨fun k hk => (Nat.not_lt_zero _ hk).elim, fun j k hj hk _ => by omega⟩
  have hgf : RowOK x.P.GS d (fun _ => b.1) 0 4 (SCCutsPre.p1 hd).choose 3 1 G b := by
    have hf := forward hd x _ _ hadj
    have hx : G.x b = D6.center x b := hf.cut.root_lab
    refine ⟨le_rfl,?_,fun h => (Nat.not_succ_le_zero _ h).elim,?_,min_le_left _ _,?_,
      hf.cut.root_mem,Nat.zero_le _⟩
    · rw [hx]; exact hadj
    · rw [hx]; exact le_rfl
    · rw [hx]; exact hf
  obtain ⟨ha,_,_,_,_,_,hdep⟩ := facts hd x w L s ht hw i hi
  have horig := ((D0.win hd).choose_spec.2 x.V x.P.GS x.P.GS_degree_le _ _ hv G 1 l b hgf
    (by omega) (hr.trans_le hdep) k).2.1
  have hpm : (rp).F.pm i = G.pm b := by
    change D6.promote x w s (D6.book x w i) = _
    rw [ha]; rfl
  obtain ⟨hp,hq⟩ := correspond (rp).F G i b l rfl rfl hpm
    (half_eq hd x w L s ht hw l hl20 i hi hr) k
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := hmarked
  obtain ⟨_,_,_,_,_,_,_,h8',h9'⟩ := horig
  have hlo : (1/2 - 1 / (4 : ℕ) : ℝ) * l - (D0.win hd).choose ≤ l / 4 := by
    push_cast
    linarith [(D0.win hd).choose_spec.1]
  obtain ⟨a,c,e,f,_⟩ := (D0.labBase hd).choose_spec
  simp only [D0.geometry,a,c,e,f]
  rw [show (1/4 : ℝ) = 1/2 - 1 / (4 : ℕ) by norm_num]
  exact ⟨h1,h2,h3,h4,h5,h6,h7,upgrade hlo hl20 hp h8 h8',upgrade hlo hl20 hq h9 h9'⟩

end CritFPTAS.CA1V2J.P15.Labels
end
