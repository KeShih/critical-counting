import CriticalCounting.Ising.SpineMicroActive

/-!
# One independent child-list index per actual launch

The product over all micro positions collapses to one factor per child
occurrence. The nonzero-support bijection is by IDs, never by child value,
so row coincidences and repeated vertex labels retain their multiplicity.

Integration notes (review). Scope (review 2026-12-13). SpineMicroFibre proves exact finite-sum identities, with no division or hidden normalisation. Micro.select (a proof-side min' choice, not a cost statement) returns, under unique launches hu, the one active position of each child occurrence j (select_iff). install is injective and needs no hypothesis. installed_mass needs only hu and gives siteMass(install (select a) k) = childMass k = ∏_j C.prob j label (k j). installed_range uses hu and pool normalisation hm at the selected labels to show that every nonzero-mass choice vector is installed. Without hm, a `none` at an active slot keeps the deficit mass and the identity fails. sum_children, physical_fibre and physical_regroup therefore give Aug.integral(D(mains u)·F u) = ∑_q Base.law q · D q · ∑_k childMass · F(pack q (install (select (Sites q)) k)) for every real F and every (possibly signed) main-word multiplier D. The sum is over ID vectors k : Fin m → ι, so repeated labels and equal child values keep their multiplicity. The weight-bearing hypotheses are hm (∑_k P.prob j v k = 1 wherever table b s v j > 0, still assumed and not derived from generated child rows) and hu on {Base.law ≠ 0, D ≠ 0}. The review of this module was joint with SpineMicroGates.lean; see the open items listed there.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-microfibre-gates (sha256 c50542aa...); rechecked here.
-/
noncomputable section
open Finset
open CriticalCounting.Integration.Tapes
set_option linter.unusedSectionVars false

namespace CriticalCounting.Ising.Spine.Micro

open Proposal PortEvents Retain Station
variable {V ι : Type*} {n m : ℕ}

/-- This is a deterministic scan of a finite, already emitted row.
The fallback is never used under the unique-launch hypothesis. -/
def select (a : Fin (n+1) → Site V) (j : Fin m) : Fin (n+1) :=
  let I := univ.filter fun i => active i j (a i)
  if h : I.Nonempty then I.min' h else 0

theorem select_iff (a : Fin (n+1) → Site V)
    (hu : ∀ j : Fin m, ∃! i, active i j (a i)) (i : Fin (n+1)) (j : Fin m) :
    active i j (a i) ↔ i = select a j := by
  let I := univ.filter fun p => active p j (a p)
  obtain ⟨k,hk,hunique⟩ := hu j
  have hI : I.Nonempty := ⟨k, mem_filter.mpr ⟨mem_univ _, hk⟩⟩
  have hs : active (select a j) j (a (select a j)) := by
    change active (if h : I.Nonempty then I.min' h else 0) j
      (a (if h : I.Nonempty then I.min' h else 0))
    rw [dif_pos hI]
    exact (mem_filter.mp (min'_mem I hI)).2
  exact ⟨fun hi => (hunique i hi).trans (hunique _ hs).symm, fun hi => hi.symm ▸ hs⟩

def install (l : Fin m → Fin (n+1)) (k : Fin m → ι) : Choices n m ι :=
  fun p => if p.1 = l p.2 then some (k p.2) else none

theorem install_here (l : Fin m → Fin (n+1)) (k : Fin m → ι) (j : Fin m) :
    install l k (l j,j) = some (k j) := by simp [install]

theorem install_injective (l : Fin m → Fin (n+1)) :
    Function.Injective (install (ι := ι) l) := by
  intro k k' h
  funext j
  have he := congrFun h (l j,j)
  simpa only [install_here, Option.some.injEq] using he

variable [Fintype ι] [DecidableEq ι] (C : Pool m V ι)
  (a : Fin (n+1) → Site V)

def siteMass (r : Choices n m ι) : ℝ :=
  ∏ p : Fin (n+1) × Fin m, conditional C p.1 p.2 (a p.1) (r p)

def childMass (k : Fin m → ι) : ℝ :=
  ∏ j, C.prob j (a (select a j)).label (k j)

theorem installed_mass (hu : ∀ j : Fin m, ∃! i, active i j (a i))
    (k : Fin m → ι) : siteMass C a (install (select a) k) = childMass C a k := by
  rw [siteMass, Fintype.prod_prod_type, prod_comm, childMass]
  refine prod_congr rfl (fun j _ => ?_)
  rw [prod_eq_single (select a j)]
  · have h := (select_iff a hu (select a j) j).mpr rfl
    rw [install_here, conditional, if_pos h]
  · intro i _ hi
    have hn := mt (select_iff a hu i j).mp hi
    rw [conditional_idle C i j (a i) hn]
    simp [install, hi]
  · simp

theorem installed_range (hu : ∀ j : Fin m, ∃! i, active i j (a i))
    (hm : ∀ j : Fin m, ∑ k, C.prob j (a (select a j)).label k = 1)
    (r : Choices n m ι) (hr : siteMass C a r ≠ 0) :
    ∃ k, install (select a) k = r := by
  unfold siteMass at hr
  have hnonzero : ∀ i j, conditional C i j (a i) (r (i,j)) ≠ 0 :=
    fun i j => prod_ne_zero_iff.mp hr (i,j) (mem_univ _)
  have hex : ∀ j : Fin m, ∃ k, r (select a j,j) = some k := by
    intro j
    obtain ⟨k,hk,_⟩ := active_live C (select a j) j (a (select a j))
      ((select_iff a hu (select a j) j).mpr rfl) (hm j) _ (hnonzero _ _)
    exact ⟨k,hk⟩
  choose k hk using hex
  refine ⟨k, ?_⟩
  funext p
  obtain ⟨i,j⟩ := p
  by_cases hi : i = select a j
  · subst i
    exact (install_here _ _ j).trans (hk j).symm
  · have hn := mt (select_iff a hu i j).mp hi
    have hid := idle_live C i j (a i) hn _ (hnonzero i j)
    simp [install, hi, hid]

theorem sum_children (hu : ∀ j : Fin m, ∃! i, active i j (a i))
    (hm : ∀ j : Fin m, ∑ k, C.prob j (a (select a j)).label k = 1)
    (F : Choices n m ι → ℝ) :
    (∑ r, siteMass C a r * F r) =
      ∑ k, childMass C a k * F (install (select a) k) := by
  symm
  refine Fintype.sum_of_injective (install (select a)) (install_injective (select a))
    _ _ (fun r hr => ?_) (fun k => ?_)
  · have hz : siteMass C a r = 0 := by
      by_contra h
      exact hr (installed_range C a hu hm r h)
    exact mul_eq_zero_of_left hz _
  · rw [installed_mass C a hu]

section Graph

variable {E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {Δ : ℕ} (G : WeightedMultigraph V E) (pf ps : E → Fin Δ)
  (U : Finset (V × Fin Δ)) (x : V × Fin Δ)
  (hΔ : 2 ≤ Δ) (hinj : Function.Injective (G.endPort pf ps))
  (s : PlaneShape) (B : ℕ) (b : PlaneShape → (V × Fin Δ) → ℝ)
  (S : (V × Fin Δ) → ℝ) (hv : ∀ v, Proposal.Batch.Valid (table b s v) (S v))
  (owner n : ℕ) (P : Pool (arity s) (V × Fin Δ) ι)

local notation "Letter" => Lift.Symbol (Option (XDart V E Δ)) (arity s) B
local notation "Base" => Physical.chain G pf ps U x hΔ hinj s B b S hv n
local notation "Aug" => physical G pf ps U x hΔ hinj s B b S hv owner n P

def rowSites (q : Fin (n+1) → Letter) (i : Fin (n+1)) : Site (V × Fin Δ) :=
  Emit.readSite G pf ps x owner (owner+1) s (q i)

local notation "Sites" => rowSites G pf ps x s B owner n

theorem physical_fibre
    (hm : ∀ (j : Fin (arity s)) v, 0 < table b s v j.val → ∑ k, P.prob j v k = 1)
    (q : Fin (n+1) → Letter) (hq : (Base).law q ≠ 0)
    (hu : ∀ j : Fin (arity s), ∃! i, active i j (Sites q i))
    (F : (Pos n (arity s) → Cell Letter ι) → ℝ) :
    (∑ r, siteMass P (Sites q) r * F (pack q r)) =
      ∑ k, childMass P (Sites q) k * F (pack q (install (select (Sites q)) k)) := by
  refine sum_children P (Sites q) hu ?_ (fun r => F (pack q r))
  intro j
  have ha := (select_iff (Sites q) hu (select (Sites q) j) j).mpr rfl
  exact hm j _ (physical_active_table G pf ps U x hΔ hinj s B b S hv owner n
    q hq _ j ha)

/-- A support-localized test may depend arbitrarily on the installed IDs,
and the base multiplier may be signed. In particular, the unique-launch
hypothesis is needed only when the bare path and that multiplier are live. -/
theorem physical_regroup
    (hm : ∀ (j : Fin (arity s)) v, 0 < table b s v j.val → ∑ k, P.prob j v k = 1)
    (D : (Fin (n+1) → Letter) → ℝ)
    (hu : ∀ q, (Base).law q ≠ 0 → D q ≠ 0 →
      ∀ j : Fin (arity s), ∃! i, active i j (Sites q i))
    (F : (Pos n (arity s) → Cell Letter ι) → ℝ) :
    (Aug).integral (fun u => D (mains (arity s) u) * F u) =
      ∑ q, (Base).law q * (D q *
        ∑ k, childMass P (Sites q) k * F (pack q (install (select (Sites q)) k))) := by
  let _ : DecidableEq Letter := symbolEq V E Δ (arity s) B
  rw [physical_disintegrate]
  refine sum_congr rfl (fun q _ => ?_)
  by_cases hq : (Base).law q = 0
  · simp only [hq, zero_mul]
  by_cases hd : D q = 0
  · simp only [mains_pack, hd, zero_mul, mul_zero, sum_const_zero]
  apply congrArg ((Base).law q * ·)
  rw [← physical_fibre G pf ps U x hΔ hinj s B b S hv owner n P hm q hq (hu q hq hd) F,
    mul_sum]
  refine sum_congr rfl (fun r _ => ?_)
  rw [mains_pack]
  exact mul_left_comm (siteMass P (Sites q) r) (D q) (F (pack q r))

end Graph
end CriticalCounting.Ising.Spine.Micro
