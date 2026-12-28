import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P16_core_Coarse
import CritFPTAS.CA1V2_P16K3_Norm_cx_Interior

/-!
# A product estimate on the signed classes suffices

A configuration contains one letter for each nonempty priority list
and one component at each permanent site of the signature. Different
classes reuse the same letters. A singleton at a free site is charged
only through that site's marked logarithm. The residual scalar in each
class is taken after summing all placements of that class, so deletion
bounds on partial sums of the optional gas are unnecessary here.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.NormCX.Keys
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K P16K2 P16K2S
open Classical Copies
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 4096

section Combinatorics
variable {d t : ℕ} (P : Finset ℕ) (K : Finset (Key d t))
local notation "R₀" => (List (D2.Row d))

def lists : Finset R₀ := K.biUnion fun k => univ.image k

abbrev Atom := (↥P) ⊕ (Fin t × ↥(lists K))

def must (j : Fin t) (b : R₀) : Prop := j.rev.val ∉ P ∧ b.length = 1

def marks : Atom P K → Finset (Fin t)
  | .inl _ => ∅
  | .inr (j,_) => {j}

def singles : Atom P K → Finset (Fin t)
  | .inl _ => ∅
  | .inr (j,b) => if must P j b.1 then {j} else ∅

def sig : Atom P K → Finset ℕ
  | .inl i => {i.val}
  | .inr _ => ∅

def left (D : Witness.Sig P) : Finset ↥P :=
  univ.filter fun i => i.1 ∈ D.val

def letter (k : Key d t) (hk : k ∈ K) (j : Fin t) : Fin t × ↥(lists K) :=
  (j,⟨k j,mem_biUnion.mpr ⟨k,hk,mem_image_of_mem _ (mem_univ j)⟩⟩)

def right (k : Key d t) (hk : k ∈ K) : Finset (Fin t × ↥(lists K)) :=
  (support k).image (letter K k hk)

def config (D : Witness.Sig P) (k : Key d t) (hk : k ∈ K) : Finset (Atom P K) :=
  (left P D).disjSum (right K k hk)

variable (D : Witness.Sig P) (k : Key d t) (hk : k ∈ K)
local notation "C₀" => (config P K D k hk)

lemma left_mem (i : ↥P) : Sum.inl i ∈ C₀ ↔ i.val ∈ D.val := by
  simp [config,left]

lemma right_mem (j : Fin t) (b : ↥(lists K)) :
    Sum.inr (j,b) ∈ C₀ ↔ j ∈ support k ∧ k j = b.val := by
  simp only [config,inr_mem_disjSum,right,mem_image]
  constructor
  · rintro ⟨i,hi,he⟩
    have hij : i = j := congrArg Prod.fst he
    subst i
    exact ⟨hi,congrArg (fun p => p.2.val) he⟩
  rintro ⟨hj,hb⟩
  exact ⟨j,hj,Prod.ext rfl (Subtype.ext hb)⟩

lemma sep (γ : Atom P K) (hγ : γ ∈ C₀) (γ' : Atom P K) (hγ' : γ' ∈ C₀) (hne : γ ≠ γ') :
    Disjoint (marks P K γ) (marks P K γ') ∧ Disjoint (sig P K γ) (sig P K γ') := by
  rcases γ with i | ⟨j,b⟩ <;> rcases γ' with l | ⟨j',b'⟩
  · have h : i.val ≠ l.val := fun h => hne (congrArg Sum.inl (Subtype.ext h))
    simp [marks,sig,h]
  · simp [marks,sig]
  · simp [marks,sig]
  have h1 := ((right_mem P K D k hk j b).mp hγ).2
  have h2 := ((right_mem P K D k hk j' b').mp hγ').2
  have h : j ≠ j' := by
    rintro rfl
    exact hne (congrArg Sum.inr (Prod.ext rfl (Subtype.ext (h1.symm.trans h2))))
  simp [marks,sig,h]

lemma signatures : D.val = (C₀).biUnion (sig P K) := by
  ext i
  rw [mem_biUnion]
  constructor
  · intro hi
    let j : ↥P := ⟨i,mem_powerset.mp D.2 hi⟩
    exact ⟨.inl j,(left_mem P K D k hk j).mpr hi,mem_singleton_self _⟩
  rintro ⟨j,hj,he⟩
  rcases j with j | j
  · exact (mem_singleton.mp he).symm ▸ (left_mem P K D k hk j).mp hj
  exact False.elim (notMem_empty _ he)

lemma mark_union : (C₀).biUnion (marks P K) = support k := by
  ext j
  rw [mem_biUnion]
  constructor
  · rintro ⟨i,hi,he⟩
    rcases i with i | ⟨l,b⟩
    · exact False.elim (notMem_empty _ he)
    exact (mem_singleton.mp he).symm ▸ ((right_mem P K D k hk l b).mp hi).1
  intro hj
  exact ⟨.inr (letter K k hk j),(right_mem P K D k hk j _).mpr ⟨hj,rfl⟩,mem_singleton_self _⟩

lemma single_union : (C₀).biUnion (singles P K) = univ.filter (fun j => must P j (k j)) := by
  ext j
  rw [mem_biUnion,mem_filter, and_iff_right (mem_univ _)]
  constructor
  · rintro ⟨i,hi,he⟩
    rcases i with i | ⟨l,b⟩
    · exact False.elim (notMem_empty _ he)
    simp only [singles] at he
    split at he
    next h =>
      rw [mem_singleton.mp he,((right_mem P K D k hk l b).mp hi).2]
      exact h
    exact False.elim (notMem_empty _ he)
  intro hj
  have hs : j ∈ support k := mem_filter.mpr ⟨mem_univ _,fun he => by
    have h := hj.2
    simp [he] at h⟩
  refine ⟨.inr (letter K k hk j),(right_mem P K D k hk j _).mpr ⟨hs,rfl⟩,?_⟩
  simp [singles,letter,hj]

theorem inject {l : Key d t} {hl : l ∈ K} (he : C₀ = config P K D l hl) : k = l := by
  funext j
  have hs := mark_union P K D k hk
  rw [he,mark_union] at hs
  by_cases hj : j ∈ support k
  · have hm : Sum.inr (letter K k hk j) ∈ C₀ :=
      (right_mem P K D k hk j _).mpr ⟨hj,rfl⟩
    rw [he] at hm
    exact (((right_mem P K D l hl j _).mp hm).2).symm
  have hj' : j ∉ support l := hs ▸ hj
  simp [support] at hj hj'
  exact hj.trans hj'.symm

variable (p : ℕ → ℝ) (q : Fin t → List (D2.Row d) → ℝ)

def wt : Atom P K → ℝ
  | .inl j => p j.1
  | .inr (j,b) => q j b.val

theorem product :
    ∏ a ∈ C₀, wt P K p q a = (∏ i ∈ D.val, p i) * ∏ j ∈ support k, q j (k j) := by
  rw [config,prod_disjSum]
  apply congrArg₂ (· * ·)
  · refine prod_bij (fun i _ => i.val) (fun i hi => (mem_filter.mp hi).2)
      (fun i _ j _ he => Subtype.ext he) ?_ (fun _ _ => rfl)
    intro i hi
    exact ⟨⟨i,mem_powerset.mp D.2 hi⟩,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩
  · rw [right,prod_image (by intro i _ j _ h; exact congrArg Prod.fst h)]
    rfl

def cls : Finset (Finset (Atom P K)) :=
  if h : k ∈ K then {config P K D k h} else ∅

lemma mem_cls {ρ : Finset (Atom P K)} (hρ : ρ ∈ cls P K D k) :
    ∃ h : k ∈ K, ρ = config P K D k h := by
  unfold cls at hρ
  split at hρ
  next h => exact ⟨h,mem_singleton.mp hρ⟩
  exact False.elim (notMem_empty _ hρ)

def blank (_ : Finset (Fin 0)) : ℂ := 1

def envelope (_ : Finset (Fin 0)) : ℂ :=
  ((∑ ρ ∈ cls P K D k, ∏ a ∈ ρ, wt P K p q a : ℝ) : ℂ)

theorem cost (hp : ∀ i, 0 ≤ p i) (hq : ∀ j a, 0 ≤ q j a) :
    Connected.cost blank (envelope P K D k p q) 0 =
      ∑ ρ ∈ cls P K D k, ∏ a ∈ ρ, wt P K p q a := by
  have hr := Connected.separate blank (envelope P K D k p q) rfl ∅
  simp only [powerset_empty,sum_singleton,blank,mul_one] at hr
  rw [Connected.cost,sum_eq_single ∅,← hr]
  · have hw (a : Atom P K) : 0 ≤ wt P K p q a := by
      rcases a with i | ⟨j,b⟩
      · exact hp _
      · exact hq _ _
    rw [zero_mul,Real.exp_zero,mul_one,envelope,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sum_nonneg fun ρ _ =>
      prod_nonneg fun a _ => hw a)]
  · exact fun a _ ha => False.elim (ha (Subsingleton.elim a ∅))
  · exact fun hn => (hn (mem_univ _)).elim

theorem at_key (hp : ∀ i, 0 ≤ p i) (hq : ∀ j a, 0 ≤ q j a) (h : k ∈ K) :
    Connected.cost blank (envelope P K D k p q) 0 =
      (∏ i ∈ D.val, p i) * ∏ j ∈ support k, q j (k j) := by
  rw [cost P K D k p q hp hq,cls,dif_pos h,sum_singleton,product]

def free (c : ℝ) : ℝ :=
  (∑ i : ↥P, p i.val * c) +
    ∑ j, ∑ a : ↥(lists K), if must P j a.val then 0 else q j a.val

def marked (j : Fin t) : ℝ := ∑ a : ↥(lists K), q j a.val

lemma singles_sub (a : Atom P K) : singles P K a ⊆ marks P K a := by
  rcases a with i | ⟨j,b⟩
  · exact empty_subset _
  by_cases h : must P j b.val <;> simp [marks,singles,h]

lemma single_charge (i j : Fin t) (s : Finset (Fin t)) (hs : s ⊆ {i}) (b : ℝ) :
    (∑ A : Finset (Fin t), if j ∈ A ∧ s ⊆ A ∧ A ⊆ {i} then b else 0) =
      if i = j then b else 0 := by
  rw [sum_eq_single {i}]
  · simp [hs,eq_comm]
  · intro A _ hn
    apply if_neg
    rintro ⟨hj,_,ha⟩
    have he := mem_singleton.mp (ha hj)
    exact hn (Subset.antisymm ha (singleton_subset_iff.mpr (he ▸ hj)))
  · simp

end Combinatorics

section Components

variable {d : ℕ} (x : Instc d) (w : Word d x.t) (K : Finset (Key d x.t))
  (p : ℕ → ℝ) (q : Fin x.t → List (D2.Row d) → ℝ)
  (hp : ∀ i, 0 ≤ p i) (hq : ∀ j a, 0 ≤ q j a)
local notation "P₀" => (permBare x.P w)

abbrev system : altCore.FineSys x.P w blank (fun D k => envelope P₀ K D k p q) 0 where
  Γ := Atom P₀ K
  fin := inferInstance
  deq := inferInstance
  marks := marks P₀ K
  singles := singles P₀ K
  sig := sig P₀ K
  W := wt P₀ K p q
  W_nonneg := by
    rintro (i|⟨j,a⟩)
    · exact hp _
    · exact hq _ _
  singles_sub := singles_sub P₀ K
  cls := cls P₀ K
  cls_sep := by
    intro D k ρ hρ
    obtain ⟨h,rfl⟩ := mem_cls _ _ _ _ hρ
    exact sep P₀ K D k h
  cls_sig := by
    intro D k ρ hρ
    obtain ⟨h,rfl⟩ := mem_cls _ _ _ _ hρ
    exact signatures P₀ K D k h
  cls_allows := by
    intro D k ρ hρ J
    obtain ⟨h,rfl⟩ := mem_cls _ _ _ _ hρ
    rw [mark_union,single_union]
    have he : univ.filter (fun j => must P₀ j (k j)) = altCore.keySingles x w k := by
      ext i
      rw [altCore.keySingles,mem_filter,mem_filter]
      rfl
    rw [he]
    exact altCore.allows_iff x w k J
  cls_key := by
    intro D k k' ρ hρ hρ'
    obtain ⟨h,rfl⟩ := mem_cls _ _ _ _ hρ
    obtain ⟨h',he⟩ := mem_cls _ _ _ _ hρ'
    exact inject P₀ K D k h he
  dom := fun D k => le_of_eq (cost P₀ K D k p q hp hq)

theorem free_eq (c : ℝ) :
    (system x w K p q hp hq).unmarked c = free P₀ K p q c := by
  simp only [altCore.FineSys.unmarked,system]
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,free]
  apply congrArg₂ (· + ·)
  · simp [wt,singles,sig]
  refine sum_congr rfl fun j _ => sum_congr rfl fun a _ => ?_
  by_cases h : must P₀ j a.val <;> simp [wt,singles,sig,h]

theorem marked_eq (c : ℝ) (j : Fin x.t) :
    (system x w K p q hp hq).markedAt c j = marked K q j := by
  simp only [altCore.FineSys.markedAt,system]
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  have h₀ (s : Finset (Fin x.t)) : ¬ (j ∈ s ∧ ∅ ⊆ s ∧ s ⊆ ∅) :=
    fun h => notMem_empty _ (h.2.2 h.1)
  simp only [marks,sig,wt,card_empty,pow_zero,mul_one,singles,card_singleton,h₀,
    if_false,sum_const_zero,zero_add]
  rw [sum_eq_single j]
  · refine sum_congr rfl fun a _ => ?_
    exact (single_charge j j _ (singles_sub P₀ K (.inr (j,a))) (q j a.val)).trans (if_pos rfl)
  · intro i _ hij
    refine sum_eq_zero fun a _ => ?_
    exact (single_charge i j _ (singles_sub P₀ K (.inr (i,a))) (q i a.val)).trans (if_neg hij)
  · simp

end Components

section Apply
open altAgy altAgy.W2
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
  (f : Predict.Units hd Q ε h p x) (r : Predict.Input hd Q ε h p x)
  (u : U3) (z v : ℂ) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (θ : Fin x.t → Fin m)
local notation "P₀" => (permBare x.P w)
local notation "K₀" => (names hd Q ε h p x w)
local notation "L₀" => (plan hd Q ε h)
local notation "c₀" => (altCore.cperm hd ε h)
local notation "E₀" => (scoreEOf hd Q ε h p x f w η a)
local notation "ℓ₀" => (linear (play hd Q ε h p x f r (Score.view hd Q ε h p x η) a u z v) w)
local notation "χ₀" => (KBDTol.χ (D0.tolerance hd ε h))
local notation "B₀" => (D0.base0 hd ε h)
local notation "I₀" => (Copies.inner hd Q ε h p x w η a u z v θ)

/-- The only class estimate needed for the product construction. The
permanent prices and the row prices may depend on the integration order. -/
def ProductBound : Prop :=
  ∃ (E : ℝ) (g : ℕ → ℝ) (q : Fin x.t → List (D2.Row d) → ℝ),
    (∀ i, 0 ≤ g i) ∧ (∀ j b, 0 ≤ q j b) ∧
    (∀ D : Witness.Sig P₀, ∀ k ∈ K₀, ‖I₀ D k‖ ≤
      Real.exp E * ((∏ i ∈ D.val, g i) * ∏ j ∈ support k, q j (k j))) ∧
    2 * (E + free P₀ K₀ g q c₀) + (∑ j, Real.log (1 + marked K₀ q j ^ 2)) ≤
      2 * (ℓ₀ + χ₀ * E₀ + Real.log B₀)

theorem normAt_of_product (he : ProductBound hd Q ε h p x f r u z v w η a θ) :
    NormAt hd Q ε h p x f r u z v w η a θ := by
  obtain ⟨E,g,q,hg,hq,hp,hb⟩ := he
  refine ⟨Fin 0,inferInstance,inferInstance,blank,fun D k => envelope P₀ K₀ D k g q,
    0,E,system x w K₀ g q hg hq,?_,?_⟩
  · intro D k
    have hwt := Witness.price P₀ (zero_lt_one.trans_le (D0.base0_ge hd ε h))
      (D0.tolerance_pos hd ε h).2.2.2.2.1 D
    rw [Copies.normalized,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hwt,
      ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hwt.le
    by_cases hk : k ∈ K₀
    · rw [at_key P₀ K₀ D k g q hg hq hk]
      exact hp D k hk
    have hz : I₀ D k = 0 := by
      unfold Copies.inner
      refine sum_eq_zero fun i hi => ?_
      have hi' := (mem_filter.mp (mem_filter.mp hi).1).2
      exact absurd (hi' ▸ mem_image_of_mem _ (mem_univ i)) hk
    rw [hz,norm_zero]
    exact mul_nonneg (Real.exp_pos _).le (Connected.cost_nonneg ..)
  · simp only [free_eq,marked_eq]
    exact hb

/-- Direct test restricted to the supported redraws. Arbitrary status
tables, including those with zero mass, are still included here. -/
def Products : Prop :=
  ∀ b : Word d x.t, x.P.live b → maskBare x.P x.n x.T b ≠ 0 →
    ∀ y : D6.Sample L₀ p x, y.1 ∈ indepSets x.P.G x.P.S →
    Stop.legal hd Q ε h p x (Score.view hd Q ε h p x y) →
    ∀ A t, ProductBound hd Q ε h p x f r u z v b y A t

theorem legal_of_products (he : Products hd Q ε h p x f r u z v) :
    Redraw.LegalCore hd Q ε h p x u z v f r := by
  intro b hb hm y hy hl A t
  exact normAt_of_product hd Q ε h p x f r u z v b y A t (he b hb hm y hy hl A t)

def OuterProducts (s : ℝ) : Prop :=
  (L₀).block.g < x.t → x.t < x.P.S.card →
    (∃ b : Word d x.t, x.P.live b ∧ maskBare x.P x.n x.T b ≠ 0) →
    ∀ y : U3, y ≠ 0 → (∀ j, ‖y j‖ ≤ (L₀).K.ρu) → (∃ j, s < ‖y j‖) →
    ∀ a : ℂ, a ≠ 0 → ‖a‖ ≤ Real.exp (L₀).K.ν →
    ∀ b ∈ InterpLog.tube (L₀).K.rv,
    ∃ F : Predict.Units hd Q ε h p x, Predict.Nonneg hd Q ε h p x F ∧
      Paid hd Q ε h p x F ∧ ∃ R, Products hd Q ε h p x F R y a b

theorem norm_of_outer_products (hx : OK (L₀).K ε p x)
    (ho : ∀ s : ℝ, 0 < s → s ≤ (L₀).K.ρu → Interior.CoreOn hd Q ε h p x s →
      OuterProducts hd Q ε h p x s) :
    NormCoreInterior hd Q ε h p x := by
  obtain ⟨s,hs,hs',hi⟩ := Interior.inner hd Q ε h p x hx
  apply Interior.norm_of_outside hd Q ε h p x hx hi
  intro ht hn hb y hy hy' hy'' a ha ha' b hb'
  obtain ⟨F,hF,hP,R,hR⟩ := ho s hs hs' hi ht hn hb y hy hy' hy'' a ha ha' b hb'
  exact ⟨F,hF,hP,R,legal_of_products hd Q ε h p x F R y a b hR⟩

end Apply
end CritFPTAS.CA1V2J.P16.P16K3.NormCX.Keys
end
