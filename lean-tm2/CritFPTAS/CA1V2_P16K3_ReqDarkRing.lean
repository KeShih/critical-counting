import CritFPTAS.CA1V2_P16K3_ReqDarkLoad
import CritFPTAS.CA1V2_P16K3_ReqDarkSize

/-! Peel the scalar roles attached to a matrix ring. The selected matrix
role is charged separately, so it is absent from the remaining product. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqDark
open Finset Function AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K SC.Words
open altAgy altAgyR2 altAgy.W2 Principal.Mixed ReqSelf ReqRead ConcreteD
open P16K2Skeptic.DartCX ArrowForest ReqRole
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 4096

variable {d m t : ℕ}


theorem ringTail_sub (γ : CanonComp d t) (b : Pick d t) : ringTail γ b ⊆ load γ b :=
  filter_subset _ _

theorem ringSet_decomp {γ : CanonComp d t} {b : Pick d t}
    (hr : primary b.owner ∈ ringSet γ) :
    ringSet γ = insert (primary b.owner) (ringTail γ b) := by
  ext u
  rw [mem_insert]
  by_cases he : u = primary b.owner
  · subst u
    exact iff_of_true hr (.inl rfl)
  simp only [ringSet,ringTail,load,mem_filter,mem_sdiff,mem_singleton,he,not_false_eq_true,
    and_true,false_or]

theorem ringTail_root (γ : CanonComp d t) (b : Pick d t) :
    primary b.owner ∉ ringTail γ b :=
  fun hr => (mem_sdiff.mp (ringTail_sub γ b hr)).2 (mem_singleton_self _)

theorem ringTail_diff {γ : CanonComp d t} {b : Pick d t}
    (hr : primary b.owner ∈ ringSet γ) :
    load γ b \ ringTail γ b = encode γ \ ringSet γ := by
  rw [ringSet_decomp hr]
  ext u
  simp only [load,mem_sdiff,mem_singleton,mem_insert,not_or]
  tauto

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (v : ℂ) (G : Finset (CanonPart d x.t))
  (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w)
local notation "L₀" => (plan hd Q ε h)
local notation "F₀" => (canonPart L₀ p)
local notation "σ₀" => (D0.small hd ε / 65536)
local notation "ν₀" => (D0.tube hd ε h)
local notation "α₀" => (D0.Link.alpha hd ε h)
local notation "P₀" => (PlacedRoot hd Q ε h p x w η a v α₀ G)
local notation "W₀" => (plain hd Q ε h p x w η a α₀)
local notation "Y₀" => (CanonComp d x.t)
local notation "A₀" => (ReqRole.Atom d x.t)
local notation "B₀" => (ReqRead.Kernel.Atom d)
local notation "K₀" => (ReqRead.Kernel.atom hd Q ε h p x w)
local notation "O₀" => (others hd Q ε h p x w η a α₀)
local notation "T₀" => (tilt hd Q ε h x)
variable (D : Finset (ReqRole.Atom d x.t)) (R : ReqRole.Atom d x.t → ReqRole.Atom d x.t → Prop)
  (W A : ReqRole.Atom d x.t → ℝ)
  (S : Finset (CanonComp d x.t)) (z : CanonComp d x.t → Pick d x.t)
local notation "U₁" => (fun γ => primary (Pick.owner (z γ)))
local notation "X₁" => (fun γ => O₀ γ (z γ))
variable {γ : CanonComp d x.t} {b : Pick d x.t}

theorem matrix_root_in (hz : P₀ γ b)
    (hj : b.stop = none ∧ b.row.1.ch = .mat) :
    primary b.owner ∈ ringSet γ :=
  mem_filter.mpr ⟨root_in hd Q ε h p x w η a v G hz,_,
    root_row hd Q ε h p x w η a v G hz hj.1,hj.2⟩

include hx hw in
theorem matrix_closed (hz : P₀ γ b) {π : ↥(encode γ) → ↥(encode γ)}
    (hp : Follows π) (u : ↥(encode γ)) (hu : u.val ∈ ringSet γ) :
    (π u).val ∈ ringSet γ ∧ sends u.val (π u).val := by
  obtain ⟨y,hy,hmy,hsy⟩ := matrix_target hd Q ε h p x w η hx hw hz.self
    u.property (mem_filter.mp hu).2
  rw [hp.next u ⟨y,hy⟩ hsy]
  exact ⟨mem_filter.mpr ⟨hy,hmy⟩,hsy⟩

include hx hw in
theorem matrix_orbit_basis (hz : P₀ γ b)
    (hj : b.stop = none ∧ b.row.1.ch = .mat)
    {π : ↥(encode γ) → ↥(encode γ)} (hp : Follows π) :
    ∃ k : ℕ, ∃ u : Fin (k+1) → ↥(encode γ), Orbit π 0 u ∧
      (u 0).val = primary b.owner ∧ univ.image (fun i => (u i).val) = ringSet γ := by
  let r : ↥(encode γ) := ⟨_,root_in hd Q ε h p x w η a v G hz⟩
  have hm (u : ↥(encode γ)) (hu : u.val ∈ ringSet γ) : u ∈ periodicPts π := by
    obtain ⟨q,hq,hmt⟩ := (mem_filter.mp hu).2
    exact matrix_periodic hd Q ε h p x w η hx hw hz.self (Cluster.Closed.refl _)
      hp.next u hq hmt
  have hroot : r.val ∈ ringSet γ := matrix_root_in hd Q ε h p x w η a v G hz hj
  obtain ⟨k,j,u,ho,he⟩ := first_repeat hp.reaches r
  have hj' : j = 0 := le_antisymm ((ho.per 0).mp (by rw [he]; exact hm r hroot))
    (Fin.zero_le _)
  subst j
  refine ⟨k,u,ho,congrArg Subtype.val he,?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    obtain ⟨n,hn⟩ := hp.reaches _ ((ho.per i).mpr (Fin.zero_le _)) r
    rw [←hn]
    clear hn
    induction n with
    | zero => exact hroot
    | succ n ih =>
      rw [iterate_succ_apply']
      exact (matrix_closed hd Q ε h p x w η a v G hx hw hz hp _ ih).1
  · intro hy
    let z : ↥(encode γ) := ⟨_,(mem_filter.mp hy).1⟩
    obtain ⟨n,hn⟩ := hp.reaches z (hm z hy) (u 0)
    have hstep (b : ℕ) : ∃ i, π^[b] (u 0) = u i := by
      induction b with
      | zero => exact ⟨0,rfl⟩
      | succ b ih =>
        obtain ⟨i,hi⟩ := ih
        exact ⟨ArrowForest.step 0 i,by rw [iterate_succ_apply',hi,ho.next]⟩
    obtain ⟨i,hi⟩ := hstep n
    exact mem_image.mpr ⟨i,mem_univ _,congrArg Subtype.val (hi.symm.trans hn)⟩

include hx hw in
theorem matrix_orbit (hz : P₀ γ b)
    (hj : b.stop = none ∧ b.row.1.ch = .mat)
    (hc : Cluster.Linked adj (encode γ)) :
    ∃ k : ℕ, ∃ u : Fin (k+1) → ReqRole.Atom d x.t,
      1 ≤ k ∧ u 0 = primary b.owner ∧ Injective u ∧
      (univ.erase 0).image u = ringTail γ b ∧
      ∀ i, u i ∈ encode γ ∧ isMat (u i) ∧ sends (u i) (u (ArrowForest.step 0 i)) := by
  obtain ⟨π,hπ⟩ := exists_follows hc (fun i j k hi hk => Subtype.ext
    (receiver_unique hd Q ε h x w η hx hw hz.self j.property k.property hi hk))
  obtain ⟨k,u,ho,he,hu⟩ := matrix_orbit_basis hd Q ε h p x w η a v G hx hw hz hj hπ
  let v' := fun i => (u i).val
  have hi : Injective v' := fun _ _ h => ho.inj (Subtype.ext h)
  have hm (i) : v' i ∈ ringSet γ := by
    rw [←hu]
    exact mem_image_of_mem _ (mem_univ i)
  have hs (i) : sends (v' i) (v' (ArrowForest.step 0 i)) := by
    have hy := (matrix_closed hd Q ε h p x w η a v G hx hw hz hπ (u i) (hm i)).2
    rw [ho.next] at hy
    exact hy
  refine ⟨k,v',?_,he,hi,?_,fun i =>
    ⟨(u i).property,(mem_filter.mp (hm i)).2,hs i⟩⟩
  · by_contra hzK
    have hh : ArrowForest.step 0 (0 : Fin (k+1)) = 0 := by rw [ArrowForest.step,dif_neg (by change ¬0 < k; omega)]
    have hx' : v' 0 = primary b.owner := he
    have hf := hs 0
    rw [hh,hx'] at hf
    exact matrix_irrefl hd Q ε h p x w η a v G hz hj hf
  · ext y
    constructor
    · intro hy
      obtain ⟨i,hi',rfl⟩ := mem_image.mp hy
      obtain ⟨hmem,hmat⟩ := mem_filter.mp (hm i)
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hmem,fun he' =>
        (mem_erase.mp hi').1 (hi ((mem_singleton.mp he').trans he.symm))⟩,hmat⟩
    · intro hy
      have hyr : y ∈ ringSet γ :=
        mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hy).1).1,(mem_filter.mp hy).2⟩
      rw [←hu] at hyr
      obtain ⟨i,_,rfl⟩ := mem_image.mp hyr
      refine mem_image.mpr ⟨i,mem_erase.mpr ⟨?_,mem_univ _⟩,rfl⟩
      intro hi'
      subst i
      rw [he] at hy
      exact ringTail_root γ b hy

include hx hw in
theorem matrix_attached (hz : P₀ γ b)
    (hj : b.stop = none ∧ b.row.1.ch = .mat)
    (hc : Cluster.Linked adj (encode γ))
    (hr : ∀ u ∈ encode γ, ∀ y ∈ encode γ, sends u y → ScalarRole u → R u y) :
    Attached R (ringSet γ) (encode γ \ ringSet γ) := by
  obtain ⟨π,hπ⟩ := exists_follows hc (fun i j k hi hk => Subtype.ext
    (receiver_unique hd Q ε h x w η hx hw hz.self j.property k.property hi hk))
  obtain ⟨k,u,ho,_,hu⟩ := matrix_orbit_basis hd Q ε h p x w η a v G hx hw hz hj hπ
  rw [←hu]
  refine orbit_attached R hπ.reaches ho ?_
  intro y hy
  have he : π y ≠ y := fun h => hy (mk_mem_periodicPts (show 0 < 1 by decide) h)
  exact hr y.val y.property _ (π y).property (hπ.edge y he)
    (nonperiodic_scalar hd Q ε h p x w η hx hw hz.self (Cluster.Closed.refl _)
      hπ.next hπ.edge y hy)
end CritFPTAS.CA1V2J.P16.P16K3.ReqDark
end
