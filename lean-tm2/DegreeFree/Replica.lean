import DegreeFree.Threshold.Correlation

/-!
Two independent copies of a ferromagnet can be expanded edge by edge.
On each summand there is a set D of edges where the two copies have the
same spin product. All character moments are nonnegative on the summand.
A simultaneous flip constant along D preserves the summand.
-/

open Finset
namespace CriticalCounting.Threshold.Spin
noncomputable section
variable {V E : Type}

def unitChar (_ : Config V) : ℝ := 1

theorem unit_char : Character (unitChar (V := V)) :=
  ⟨fun _ _ => by simp [unitChar], fun _ => .inl rfl⟩

def ConstantOn (D : Finset E) (edge : E → V × V) (x : Config V) :=
  ∀ e ∈ D, x (edge e).1 = x (edge e).2

theorem pair_eq_one {x : Config V} {a : V × V} (h : x a.1 = x a.2) :
    pair a x = 1 := by
  unfold pair
  rw [h]
  cases x a.2 <;> norm_num [sign]

theorem pair_self (v : V) (x : Config V) : pair (v,v) x = 1 := pair_eq_one rfl

theorem pair_flip {x : Config V} {a : V × V} (h : x a.1 ≠ x a.2) :
    pair a x = -1 := by
  unfold pair
  cases he : x a.1 <;> cases he' : x a.2 <;> simp_all [sign]

theorem pair_sym (u v : V) : pair (u,v) = pair (v,u) := by
  funext x
  exact mul_comm _ _

abbrev Kernel (V : Type) := Config V → Config V → ℝ

variable [Fintype V] [DecidableEq V]

def moment₂ (B : Kernel V) (f g : Config V → ℝ) : ℝ :=
  ∑ x, ∑ y, f x * g y * B x y

def Positive (B : Kernel V) : Prop :=
  ∀ (f g : Config V → ℝ), Character f → Character g → 0 ≤ moment₂ B f g

structure Layer (B : Kernel V) (D : Finset E) (edge : E → V × V) : Prop where
  pos : Positive B
  support : ∀ x y, B x y ≠ 0 → ConstantOn D edge (translate x y)
  invariant : ∀ ξ, ConstantOn D edge ξ → ∀ x y,
    B (translate ξ x) (translate ξ y) = B x y

theorem moment₂_add (B C : Kernel V) (f g : Config V → ℝ) :
    moment₂ (fun x y => B x y + C x y) f g = moment₂ B f g + moment₂ C f g := by
  simp only [moment₂, mul_add, sum_add_distrib]

theorem moment₂_const (c : ℝ) (B : Kernel V) (f g : Config V → ℝ) :
    moment₂ (fun x y => c * B x y) f g = c * moment₂ B f g := by
  simp only [moment₂, mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  ring

theorem moment₂_pair (B : Kernel V) (f g a b : Config V → ℝ) :
    moment₂ (fun x y => a x * b y * B x y) f g =
      moment₂ B (fun x => f x * a x) (fun y => g y * b y) := by
  unfold moment₂
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  ring

theorem moment₂_sep (l r f g : Config V → ℝ) :
    moment₂ (fun x y => l x * r y) f g =
      (∑ x, f x * l x) * (∑ y, g y * r y) := by
  rw [moment₂, sum_mul]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  ring

theorem Positive.add {B C : Kernel V} (hb : Positive B) (hc : Positive C) :
    Positive (fun x y => B x y + C x y) := by
  intro f g hf hg
  rw [moment₂_add]
  exact add_nonneg (hb _ _ hf hg) (hc _ _ hf hg)

theorem Positive.const {B : Kernel V} (hb : Positive B) {c : ℝ} (hc : 0 ≤ c) :
    Positive (fun x y => c * B x y) := by
  intro f g hf hg
  rw [moment₂_const]
  exact mul_nonneg hc (hb _ _ hf hg)

theorem Positive.pair {B : Kernel V} (hb : Positive B) {a b : Config V → ℝ}
    (ha : Character a) (hc : Character b) : Positive (fun x y => a x * b y * B x y) := by
  intro f g hf hg
  rw [moment₂_pair]
  exact hb _ _ (hf.mul ha) (hg.mul hc)

def same (B : Kernel V) (a : V × V) (c : ℝ) : Kernel V :=
  fun x y => B x y + c^2 * (pair a x * pair a y * B x y)

def cross (B : Kernel V) (a : V × V) (c : ℝ) : Kernel V :=
  fun x y => c * (pair a x * B x y + pair a y * B x y)

theorem Layer.same {D : Finset E} {edge : E → V × V} {B : Kernel V}
    (h : Layer B D edge) (a : V × V) (c : ℝ) : Layer (Spin.same B a c) D edge := by
  refine ⟨h.pos.add ((h.pos.pair (pair_char a) (pair_char a)).const (sq_nonneg c)), ?_, ?_⟩
  · intro x y hxy
    exact h.support x y (fun he => hxy (by simp [Spin.same, he]))
  · intro ξ hξ x y
    unfold Spin.same
    rw [h.invariant ξ hξ x y, (pair_char a).1, (pair_char a).1 ξ y]
    rcases (pair_char a).2 ξ with he|he <;> rw [he] <;> ring

theorem Layer.cross [DecidableEq E] {D : Finset E} {edge : E → V × V} {B : Kernel V}
    (h : Layer B D edge) (e : E) {c : ℝ} (hc : 0 ≤ c) :
    Layer (Spin.cross B (edge e) c) (insert e D) edge := by
  refine ⟨?_, ?_, ?_⟩
  · have hpos := ((h.pos.pair (pair_char (edge e)) unit_char).add
      (h.pos.pair unit_char (pair_char (edge e)))).const hc
    unfold Spin.cross
    simpa only [unitChar, one_mul, mul_one] using hpos
  · intro x y hxy b hb
    rcases mem_insert.mp hb with rfl|hb
    · by_contra hn
      have eq := pair_flip (a := edge b) hn
      rw [(pair_char (edge b)).1] at eq
      apply hxy
      unfold Spin.cross
      rcases (pair_char (edge b)).2 x with hx|hx <;>
        rcases (pair_char (edge b)).2 y with hy|hy <;> rw [hx,hy] at eq ⊢ <;> norm_num at eq <;> ring
    · exact h.support _ _ (fun he => hxy (by simp [Spin.cross, he])) b hb
  · intro ξ hξ x y
    have h₁ := hξ e (mem_insert_self _ _)
    have h₂ : ConstantOn D edge ξ := fun i hi => hξ i (mem_insert_of_mem hi)
    unfold Spin.cross
    rw [h.invariant ξ h₂ x y, (pair_char _).1, (pair_char _).1 ξ y,
      pair_eq_one (a := edge e) h₁, one_mul, one_mul]

/-- A linear inequality on the two copies follows if it holds on each layer. -/
theorem replica_induction (A : Finset E) (edge : E → V × V) (t : E → ℝ)
    (ht : ∀ e ∈ A, 0 ≤ t e) (P : Kernel V → Prop)
    (hadd : ∀ B C, P B → P C → P (fun x y => B x y + C x y))
    (hl : ∀ D ⊆ A, ∀ B, Layer B D edge → P B) :
    P (fun x y => weight A edge t x * weight A edge t y) := by
  classical
  suffices aux : ∀ U : Finset E, U ⊆ A → ∀ D ⊆ A, ∀ B, Layer B D edge →
      P (fun x y => weight U edge t x * weight U edge t y * B x y) by
    have hem : Layer (fun _ _ => 1) ∅ edge := by
      refine ⟨?_, fun x y _ e he => (notMem_empty _ he).elim, fun _ _ _ _ => rfl⟩
      intro f g hf hg
      simp only [moment₂, mul_one, ← mul_sum, ← sum_mul]
      exact mul_nonneg hf.total hg.total
    simpa using aux A (Subset.refl _) ∅ (empty_subset _) _ hem
  intro U
  induction U using Finset.induction_on with
  | empty =>
    intro _ D hD B hB
    simpa [weight] using hl D hD B hB
  | @insert e U he ih =>
    intro hU D hD B hB
    have hu : U ⊆ A := (subset_insert _ _).trans hU
    have ha := hU (mem_insert_self _ _)
    have hr := hadd _ _ (ih hu D hD _ (hB.same (edge e) (t e)))
      (ih hu (insert e D) (insert_subset ha hD) _ (hB.cross e (ht _ ha)))
    convert hr using 1
    funext x y
    unfold weight same cross
    rw [prod_insert he, prod_insert he]
    ring

end
end CriticalCounting.Threshold.Spin
