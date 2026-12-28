import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P2
import CritFPTAS.CA1V2_P3_Local
import CritFPTAS.KIDFinal
import CritFPTAS.SCB25Final
import CritFPTAS.SCChainN_r7_active_bias

/-!
# CA-1 v2, P3. Repeated continuations

A single sequence of addresses handles both directions. For each legal
length we do the one-site replacement at the next pivot, after testing
against the accumulated factors. Only then is the interior integrated.
The success and exhaustion terms use the same interior of length k, with
k and k+1 continuations respectively (words.md:99–106).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P3

open AH SC.Phi SC.Words D3 Finset

variable {d : ℕ} {V : Type} [DecidableEq V] {P : DirectedProblem V d}

namespace Path

def spins (χ : ℕ → ℕ) (k : ℕ) (σ : Spins d) :=
  (List.range k).map fun j => σ.blocked (χ (j+1))

def vacancies (χ : ℕ → ℕ) (k : ℕ) (σ : Spins d) :=
  ((List.range k).map fun j => 1 - σ.a (χ (j+1))).prod

def front (χ : ℕ → ℕ) (k : ℕ) (σ : Spins d) :=
  (-1:ℝ)^k * (1 - σ.a (χ 0)) * ((spins χ k σ).map (aFac d)).prod * vacancies χ k σ

def inc (χ : ℕ → ℕ) (k : ℕ) (σ : Spins d) :=
  yInc d (σ.a (χ k)) (σ.a (χ (k+1)))

def rest (χ : ℕ → ℕ) : ℕ → Table d
  | 0 => inc χ 0
  | k+1 => fun σ => -front χ k σ * aFac d (σ.blocked (χ (k+1))) * inc χ (k+1) σ

def success (χ : ℕ → ℕ) (k : ℕ) (σ : Spins d) :=
  front χ k σ * successes σ (χ (k+1)) (χ (k+2))

def previous (χ : ℕ → ℕ) : ℕ → Table d
  | 0 => 1
  | k+1 => fun σ => -front χ k σ * aFac d (σ.blocked (χ (k+1)))

theorem rest_eq (χ : ℕ → ℕ) (k : ℕ) (σ : Spins d) :
    rest χ k σ = previous χ k σ * inc χ k σ := by
  cases k <;> simp [rest,previous]

theorem front_eq (χ : ℕ → ℕ) (k : ℕ) (σ : Spins d) :
    front χ k σ = previous χ k σ * (1 - σ.a (χ k)) := by
  cases k with
  | zero => simp [front,spins,vacancies,previous]
  | succ k =>
    simp only [front,spins,vacancies,previous,List.range_succ,List.map_append,List.map_cons,
      List.map_nil,List.prod_append,List.prod_cons,List.prod_nil,pow_succ]
    ring

variable {σ : Finset V → Spins d} {χ : ℕ → ℕ} {z : ℕ → V} {n : ℕ}
  {A : Finset V → ℝ}

structure Clean (P : DirectedProblem V d) (σ : Finset V → Spins d)
    (χ : ℕ → ℕ) (z : ℕ → V) (A : Finset V → ℝ) (n : ℕ) : Prop where
  pivot : ∀ k < n, Star P (z (k+1)) σ (χ k) (χ (k+1)) (χ (k+2))
  outside : ∀ k < n, ∀ I,
    A (insert (z (k+1)) I) = A (I.erase (z (k+1)))
  earlier : ∀ k < n, ∀ I, ∀ j < k,
    (σ (insert (z (k+1)) I)).a (χ j) = (σ (I.erase (z (k+1)))).a (χ j) ∧
    (σ (insert (z (k+1)) I)).blocked (χ (j+1)) = (σ (I.erase (z (k+1)))).blocked (χ (j+1))

theorem prev_eq (hc : Clean P σ χ z A n) {k : ℕ} (hk : k < n) (I : Finset V) :
    previous χ k (σ (insert (z (k+1)) I)) = previous χ k (σ (I.erase (z (k+1)))) := by
  cases k with
  | zero => rfl
  | succ k =>
    have he := hc.earlier _ hk I
    have hs : spins χ k (σ (insert (z (k+1+1)) I)) = spins χ k (σ (I.erase (z (k+1+1)))) :=
      List.map_congr_left fun i hi => (he i (by have := List.mem_range.mp hi; omega)).2
    have hv : vacancies χ k (σ (insert (z (k+1+1)) I)) =
        vacancies χ k (σ (I.erase (z (k+1+1)))) := by
      refine congrArg List.prod (List.map_congr_left fun i hi => ?_)
      rw [(he (i+1) (by have := List.mem_range.mp hi; omega)).1]
    simp only [previous,front,hv,hs,(he 0 (by omega)).1,(he k (by omega)).2]

theorem next (hd : 2 ≤ d) (hc : Clean P σ χ z A n) {k : ℕ} (hk : k < n) :
    expect P (fun I => A I * rest χ k (σ I)) =
      expect P (fun I => A I * success χ k (σ I)) +
      expect P (fun I => A I * rest χ (k+1) (σ I)) := by
  let B := fun I => A I * previous χ k (σ I)
  have he := run_update hd (hc.pivot k hk) (A := B) (fun I => by
    unfold B
    rw [hc.outside k hk I,prev_eq hc hk])
  refine Eq.trans ?_ (he.trans ?_)
  · refine sum_congr rfl fun I _ => ?_
    simp only [B,rest_eq,inc,mul_assoc]
  · unfold expect
    rw [← sum_add_distrib]
    refine sum_congr rfl fun I _ => ?_
    simp only [B,success,rest,front_eq,inc]
    ring

theorem unroll (hd : 2 ≤ d) (hc : Clean P σ χ z A n) :
    expect P (fun I => A I * inc χ 0 (σ I)) =
      (∑ k ∈ range n, expect P (fun I => A I * success χ k (σ I))) +
      expect P (fun I => A I * rest χ n (σ I)) := by
  suffices ∀ i ≤ n, expect P (fun I => A I * inc χ 0 (σ I)) =
      (∑ k ∈ range i, expect P (fun I => A I * success χ k (σ I))) +
      expect P (fun I => A I * rest χ i (σ I)) from this _ le_rfl
  intro i hi
  induction i with
  | zero => simp [rest]
  | succ i ih => rw [ih (by omega),next hd hc (k := i) hi,sum_range_succ,add_assoc]


def sites (z : ℕ → V) (k : ℕ) := (List.range k).map fun j => z (j+1)

/-- Geometric and read-set hypotheses for integrating k sites, leaving
the next pivot and its leaves exposed. -/
structure Segment (P : DirectedProblem V d) (σ : Finset V → Spins d)
    (χ : ℕ → ℕ) (z : ℕ → V) (A : Finset V → ℝ) (k : ℕ) : Prop where
  induced : InducedPath P.G (sites z k)
  mem : ∀ v ∈ sites z k, v ∈ P.S
  physical : ∀ I, ∀ j ≤ k+1, (σ I).a (χ j) = spinV I (z j)
  left : z 0 ∉ (sites z k).toFinset
  right : z (k+1) ∉ (sites z k).toFinset
  side : ∀ I ⊆ P.S, spins χ k (σ I) =
    sidePat P.G (sites z k) (z 0) (z (k+1)) (I \ (sites z k).toFinset)
  outer : ∀ I, A I = A (I \ (sites z k).toFinset)
  last : ∀ I, (σ I).z (χ (k+1)) = (σ (I \ (sites z k).toFinset)).z (χ (k+1))
  after : ∀ I, (σ I).a (χ (k+2)) = (σ (I \ (sites z k).toFinset)).a (χ (k+2))

def integrated (χ : ℕ → ℕ) (k : ℕ) (σ : Spins d) :=
  (-1:ℝ)^k * (1 - σ.a (χ 0)) * runRatio d (spins χ k σ)

variable {k : ℕ}

theorem integrate (hd : 2 ≤ d) (hs : Segment P σ χ z A k) (T : Table d)
    (ho : ∀ I, T (σ I) = T (σ (I \ (sites z k).toFinset)))
    (hz : ∀ I ∈ indepSets P.G P.S, z (k+1) ∈ I → T (σ I) = 0) :
    expect P (fun I => A I * (front χ k (σ I) * T (σ I))) =
      expect P (fun I => A I * (integrated χ k (σ I) * T (σ I))) := by
  let xs := sites z k
  let C (I : Finset V) : ℝ := A I * (-1:ℝ)^k * (1 - spinV I (z 0)) * T (σ I)
  let F (I : Finset V) : ℂ := if z (k+1) ∈ I then 0 else C I
  have hf : ∀ I, F I = F (I \ xs.toFinset) := by
    intro I
    unfold F C
    rw [hs.outer I,ho I]
    simp [xs,spinV,hs.left,hs.right]
  have he : ∀ I, z 0 ∈ I ∨ z (k+1) ∈ I → F I = 0 := by
    rintro I (h | h) <;> simp [F,C,spinV,h]
  have hval (I) (hI : I ∈ indepSets P.G P.S) : F I = (C I : ℂ) := by
    by_cases h : z (k+1) ∈ I
    · simp [F,C,hz I hI h,h]
    · simp [F,h]
  have hvs (I) :
      (xs.map fun x => (Vals3.vacR I x : ℂ)).prod = (vacancies χ k (σ I) : ℂ) := by
    unfold vacancies
    have prod_cast (l : List ℝ) : (l.prod : ℂ) = (l.map Complex.ofReal).prod :=
      map_list_prod Complex.ofRealHom l
    rw [prod_cast,List.map_map]
    unfold xs sites
    rw [List.map_map]
    refine congrArg List.prod (List.map_congr_left fun j hj => ?_)
    simp only [Function.comp_apply,hs.physical I (j+1) (by have := List.mem_range.mp hj; omega)]
    by_cases h : z (j+1) ∈ I <;> simp [spinV,Vals3.vacR,h]
  have e := SC.KID.lrun_integrate hd (fun G => l_run G) P xs hs.induced hs.mem
    (z 0) (z (k+1)) F hf he
  apply Complex.ofReal_injective
  unfold expect
  rw [Complex.ofReal_sum,Complex.ofReal_sum]
  refine Eq.trans ?_ (e.trans ?_)
  · refine sum_congr rfl fun I hI => ?_
    simp only [front,hval I hI,hvs,C,hs.side I ((SCAn.Poisson.mem_indepSets_iff _).mp hI).1,hs.physical I 0 (by omega),xs,
      Complex.ofReal_mul]
    ring
  · refine sum_congr rfl fun I hI => ?_
    have hratio : (runRatio d (blockedPat P.G xs (I \ xs.toFinset)) : ℂ) * F I =
        (runRatio d (spins χ k (σ I)) : ℂ) * F I := by
      by_cases h : z 0 ∈ I ∨ z (k+1) ∈ I
      · simp [he I h]
      push Not at h
      rw [blockedPat_eq_sidePat P.G xs (x0 := z 0) (x1 := z (k+1))
        (fun h' => h.1 (mem_sdiff.mp h').1) (fun h' => h.2 (mem_sdiff.mp h').1),
        hs.side I ((SCAn.Poisson.mem_indepSets_iff _).mp hI).1]
    rw [hratio,hval I hI]
    simp only [C,integrated,hs.physical I 0 (by omega),Complex.ofReal_mul]
    ring


def lastA (χ : ℕ → ℕ) (k : ℕ) (σ : Spins d) :=
  -aFac d (σ.blocked (χ (k+1))) * inc χ (k+1) σ

theorem end_vacancy (hc : Clean P σ χ z A n) (hk : k < n)
    {I} (hi : I ∈ indepSets P.G P.S) (hz : z (k+1) ∈ I) :
    (σ I).a (χ (k+1)) = 1 ∧ (σ I).a (χ (k+2)) = 0 ∧ ∀ j, (σ I).z (χ (k+1)) j = 0 := by
  have h := hc.pivot _ hk
  refine ⟨by simp [h.pivot,spinV,hz],(all_zero (h.bit I) ?_).2⟩
  rw [h.nbrs _ ((SCAn.Poisson.mem_indepSets_iff _).mp hi).1,if_pos]
  exact fun _ hb => ((SCAn.Poisson.mem_indepSets_iff _).mp hi).2 _ hz _ hb

theorem held (hs : Segment P σ χ z A k) (I : Finset V) :
    (σ I).a (χ (k+1)) = (σ (I \ (sites z k).toFinset)).a (χ (k+1)) := by
  simp [hs.physical _ (k+1) le_rfl,spinV,hs.right]

theorem success_eq (hd : 2 ≤ d) (hc : Clean P σ χ z A n) (hk : k < n) (hs : Segment P σ χ z A k) :
    expect P (fun I => A I * success χ k (σ I)) =
      expect P (fun I => A I * (integrated χ k (σ I) *
        successes (σ I) (χ (k+1)) (χ (k+2)))) := by
  apply integrate hd hs (fun s => successes s (χ (k+1)) (χ (k+2)))
  · intro I
    simp only [successes,successTail,Spins.side,hs.after I,hs.last I,held hs I]
  · intro I hi hz
    obtain ⟨h,_,hs'⟩ := end_vacancy hc hk hi hz
    exact successes_occupied _ h hs' _

theorem rest_eq_integrated (hd : 2 ≤ d) (hc : Clean P σ χ z A n) (hk : k < n)
    (hs : Segment P σ χ z A k) :
    expect P (fun I => A I * rest χ (k+1) (σ I)) =
      expect P (fun I => A I * (integrated χ k (σ I) * lastA χ k (σ I))) := by
  refine Eq.trans ?_ (integrate hd hs (lastA χ k) ?_ ?_)
  · refine sum_congr rfl fun I _ => ?_
    simp only [rest,lastA]
    ring
  · intro I
    simp only [lastA,inc,Spins.blocked,hs.after I,hs.last I,held hs I]
  · intro I hi hz
    obtain ⟨h,hy,_⟩ := end_vacancy hc hk hi hz
    simp [lastA,inc,yInc,h,hy]

end Path


def along (dir : Dir) (p i : ℕ) :=
  match dir with
  | .L => p - i
  | .R => p + i

@[simp] theorem along_zero (dir : Dir) (p : ℕ) : along dir p 0 = p := by
  cases dir <;> simp [along]

theorem along_succ (dir : Dir) (p i : ℕ) (σ : Spins d) :
    σ.path (along dir p i) dir = Path.inc (along dir p) i σ := by
  cases dir <;> simp [Spins.path,Path.inc,along,Nat.sub_sub,Nat.add_assoc]

/-- Weight in the exact order returned by the root run enumerator. -/
def outcome (dir : Dir) (p b : ℕ) (σ : Spins d) : ROut d → ℝ
  | .none => 1
  | .succ k x => (runProduct [⟨dir,p,b,k,some x.lab⟩]).eval σ
  | .exh k => (runProduct [⟨dir,p,b,k,none⟩]).eval σ

theorem outcome_succ (dir : Dir) (p b : ℕ) (σ : Spins d) (k : ℕ) (j : Fin (d-1)) (i : ℕ) :
    outcome dir p b σ (.succ k ⟨i,j⟩) =
      Path.integrated (along dir p) k σ * successTail σ (along dir p (k+1)) (along dir p (k+2)) j *
        σ.side ⟨along dir p (k+1),j⟩ := by
  simp only [outcome,runProduct,Factor.eval,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,Run.retained,Option.toList,Run.multiplier,
    Run.pattern,Run.integrated,Option.isSome,if_true,mul_one,Path.integrated,Path.spins,along_zero]
  rfl

theorem outcome_exh (dir : Dir) (p b : ℕ) (σ : Spins d) (k : ℕ) :
    outcome dir p b σ (.exh (k+1)) =
      Path.integrated (along dir p) k σ * Path.lastA (along dir p) k σ := by
  simp only [outcome,runProduct,Factor.eval,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,Run.retained,Option.toList,Run.multiplier,
    Run.pattern,Run.integrated,Option.isSome,Bool.false_eq_true,if_false,Nat.succ_ne_zero,
    Nat.add_sub_cancel,mul_one,Path.integrated,Path.spins,along_zero,Path.lastA]
  rw [← along_succ,pow_succ]
  change (-1:ℝ)^k * -1 * (1-σ.a p) * runRatio d (Path.spins (along dir p) k σ) *
    aFac d (σ.blocked (along dir p (k+1))) * σ.path (along dir p (k+1)) dir =
    (-1:ℝ)^k * (1-σ.a p) * runRatio d (Path.spins (along dir p) k σ) *
      (-aFac d (σ.blocked (along dir p (k+1))) * σ.path (along dir p (k+1)) dir)
  ring

theorem outcome_zero (dir : Dir) (p b : ℕ) (σ : Spins d) :
    outcome dir p b σ (.exh 0) = σ.path p dir := by
  simp [outcome,runProduct,Factor.eval,Run.multiplier,Run.retained]

private lemma sum_range_list (f : ℕ → ℝ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,sum_range_succ,ih]

/-- One full outgoing incidence, including the last unresolved term even
when no room remains. -/
theorem run_sum {σ : Finset V → Spins d} {dir : Dir} {g p b n : ℕ}
    {z : ℕ → V} {A : Finset V → ℝ} (hd : 2 ≤ d) (hn : g ≤ b+n)
    (hc : Path.Clean P σ (along dir p) z A (b+n-g))
    (hs : ∀ k < b+n-g, Path.Segment P σ (along dir p) z A k) :
    expect P (fun I => A I * (σ I).path p dir) =
      ((runOut g p b n dir).map fun o => expect P (fun I => A I * outcome dir p b (σ I) o)).sum := by
  let χ := along dir p
  have h0 (s : Spins d) : s.path p dir = Path.inc χ 0 s := by
    simpa using along_succ dir p 0 s
  rw [runOut,if_pos hn,List.map_append,List.sum_append,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,add_zero,SCGen.sum_map_flatMap,sum_range_list]
  simp_rw [h0]
  rw [Path.unroll hd hc]
  congr 1
  · refine sum_congr rfl fun k hk => ?_
    rw [Path.success_eq hd hc (mem_range.mp hk) (hs k (mem_range.mp hk)),List.map_map]
    unfold labels
    rw [← Fin.sum_univ_def]
    simp only [Function.comp_apply,expect,outcome_succ,successes]
    rw [sum_comm (s := (univ : Finset (Fin (d-1))))]
    refine sum_congr rfl fun I _ => ?_
    simp only [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  · generalize hlen : b+n-g = k at *
    cases k with
    | zero => simp [Path.rest,outcome_zero,h0,χ]
    | succ k =>
      rw [Path.rest_eq_integrated hd hc (Nat.lt_succ_self _) (hs k (Nat.lt_succ_self _))]
      simp only [outcome_exh]


section Physical

open CA2 ReadoutAsm AH.N.RD8S

private theorem side_slot_exists {J r : Fin d} (hr : r ≠ J) :
    ∃ j, D2.sideSlot J j = r := by
  cases d with
  | zero => exact Fin.elim0 J
  | succ d => exact Fin.exists_succAbove_eq hr

variable {x : Instc d} {w : Word d x.t}

private theorem next_adj (hw : x.P.live w) (i j : Fin x.t) (he : j.val = i.val + 1) :
    x.P.G.Adj (pivAt x.P w i) (pivAt x.P w j) := by
  have hb := SCStatic.Tr.live_to_bareLive x.P w hw
  obtain ⟨bs,hs,_,_,hn,_⟩ := SCChain.N.r7_bareAt_struct x.P w hb i
  have hp : pivAt x.P w i = bs.cur := by simp [pivAt,hs]
  rw [hp]
  exact (x.P.slot_adj _ _ _ _ (hn j he)).1

private theorem nbrs (hw : x.P.live w) (i b y : Fin x.t) (hb : b.val+1 = i.val)
    (hy : y.val = i.val+1) (β : Equiv.Perm (Fin (d-1))) (a : x.V) (ha : a ∈ x.P.S) :
    x.P.G.Adj (pivAt x.P w i) a ↔ a = pivAt x.P w b ∨ a = pivAt x.P w y ∨
      ∃ j, slotAt x.P w i (D2.sideSlot (slotL (letterAt w i)) (β j)) = some a := by
  have h := SCStatic.Tr.live_to_bareLive x.P w hw
  constructor
  · intro e
    rcases SCChain.N.r7_nbr x.P w h i ⟨e,SCStatic.Tr.pivAt_mem_S x.P w h i,ha⟩ with
      ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩ | ⟨ht,_⟩ | ⟨s,hs,hs'⟩
    · exact Or.inl (congrArg (pivAt x.P w) (Fin.ext (by omega)))
    · exact Or.inr (Or.inl (congrArg (pivAt x.P w) (Fin.ext (by omega))))
    · omega
    · obtain ⟨j,hj⟩ := side_slot_exists (J := slotL (letterAt w i)) (r := s)
        (mem_filter.mp hs).2
      refine Or.inr (Or.inr ⟨β.symm j,?_⟩)
      rw [Equiv.apply_symm_apply,hj,hs']
  · rintro (rfl | rfl | ⟨j,hj⟩)
    · exact (next_adj hw b i hb.symm).symm
    · exact next_adj hw i y hy
    · obtain ⟨bs,hs,_,_⟩ := SCStatic.Tr.bareAt_some_of_bareLive x.P w h i
      simp only [slotAt,hs] at hj
      simp only [pivAt,hs]
      exact (x.P.slot_adj _ _ _ _ hj).1

/-- The Star used by W6 and W8 is a property of the actual assignment on
any live path away from the two ends, for each choice of the side permutations. -/
theorem physical_star (hw : x.P.live w) (s : Source d x.t) (β : Beta d x.t)
    (i b y : Fin x.t) (hb : b.val+1 = i.val) (hy : y.val = i.val+1) :
    Star x.P (pivAt x.P w i) (physical x w s β) b.val i.val y.val := by
  let τ : Equiv.Perm (Fin (d-1)) := if i ∈ s.centered then 1 else β i
  let addr (j : Fin (d-1)) := slotAt x.P w i (D2.sideSlot (slotL (letterAt w i)) (τ j))
  have pa (I : Finset x.V) (j : Fin x.t) :
      (physical x w s β I).a j.val = spinV I (pivAt x.P w j) := by simp [physical]
  have pz (I : Finset x.V) (j : Fin (d-1)) :
      (physical x w s β I).z i.val j = spinO I (addr j) := by
    by_cases h : i ∈ s.centered <;> simp [physical,addr,τ,h]
  refine ⟨SCStatic.Tr.pivAt_mem_S x.P w (SCStatic.Tr.live_to_bareLive x.P w hw) i,?_,
    fun I => pa I i,?_⟩
  · intro I
    unfold Binary
    simp only [pa,pz]
    refine ⟨?_,?_,fun j => ?_⟩
    · unfold spinV
      split <;> simp
    · unfold spinV
      split <;> simp
    · cases addr j with
      | none => simp [spinO]
      | some a => simp only [spinO,spinV]; split <;> simp
  · intro I hI
    unfold Vac
    simp only [pa,pz]
    by_cases hc : ∀ a ∈ I, ¬ x.P.G.Adj (pivAt x.P w i) a
    · have h₁ : pivAt x.P w b ∉ I := fun h => hc _ h (next_adj hw b i hb.symm).symm
      have h₂ : pivAt x.P w y ∉ I := fun h => hc _ h (next_adj hw i y hy)
      have h₃ (j) : spinO I (addr j) = 0 := by
        cases he : addr j with
        | none => rfl
        | some a =>
          have ha : a ∉ I := fun h => hc _ h
            ((nbrs hw i b y hb hy τ a (hI h)).mpr (Or.inr (Or.inr ⟨j,he⟩)))
          simp [spinO,spinV,ha]
      rw [if_pos hc]
      simp [spinV,h₁,h₂,h₃]
    · rw [if_neg hc]
      push Not at hc
      obtain ⟨a,ha,e⟩ := hc
      rcases (nbrs hw i b y hb hy τ a (hI ha)).mp e with h | h | ⟨j,h⟩
      · subst a
        simp [spinV,ha]
      · subst a
        simp [spinV,ha]
      · change addr j = some a at h
        rw [← mul_prod_erase _ (fun j => 1 - spinO I (addr j)) (mem_univ j),h]
        simp [spinO,spinV,ha]


open SCB25 SCStatic.Tr

private theorem side_ne {J : Fin d} (j : Fin (d-1)) : D2.sideSlot J j ≠ J := by
  cases d with
  | zero => exact Fin.elim0 J
  | succ d => exact Fin.succAbove_ne J j

private theorem prev_pred (hw : x.P.live w) (i j : Fin x.t) (he : j.val + 1 = i.val)
    {bs : BareState x.V} (hb : bareAt x.P w i = some bs) :
    bs.pred = some (pivAt x.P w j) := by
  have hl := live_to_bareLive x.P w hw
  obtain ⟨b,hb',hcur,_⟩ := bareAt_some_of_bareLive x.P w hl j
  obtain ⟨v,bs',hs,_,heq⟩ := chosen_slot_eq_next x.P w hl j hb'
  rw [bareAt_eq_wpre, bareRun_wpre_congr x.P w he.symm i.isLt.le j.isLt,hs] at hb
  rw [← Option.some.inj hb,heq,hcur]

/-- If either pivot is unmarked by the permanent set, an edge between
them has to be a path edge. -/
theorem pivot_edge (hw : x.P.live w) {i j : Fin x.t} (hi : i.val ∉ permanents x.P w)
    (ha : x.P.G.Adj (pivAt x.P w i) (pivAt x.P w j)) :
    i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  have h := live_to_bareLive x.P w hw
  have hn : i ≠ j := fun e => ha.ne (congrArg _ e)
  by_contra he
  apply hi
  apply mem_permBare_of_ident x.P w i.isLt.le j.isLt.le
  unfold identP
  rw [bareVtx_eq_pivAt _ _ _ i.isLt,bareVtx_eq_pivAt _ _ _ j.isLt]
  exact ⟨by omega,Or.inl ⟨by omega,ha,pivAt_mem_S x.P w h i,pivAt_mem_S x.P w h j⟩⟩

theorem slot_avoids (hw : x.P.live w) (i j : Fin x.t) (r : Fin (d-1))
    (hfree : i.val ∉ permanents x.P w ∨ j.val ∉ permanents x.P w) :
    slotAt x.P w i (D2.sideSlot (slotL (letterAt w i)) r) ≠ some (pivAt x.P w j) := by
  intro he
  obtain ⟨bs,hs,_,_,hn,_⟩ := SCChain.N.r7_bareAt_struct x.P w (live_to_bareLive x.P w hw) i
  have hp : pivAt x.P w i = bs.cur := by simp [pivAt,hs]
  simp only [slotAt,hs] at he
  have ha := x.P.slot_adj _ _ _ _ he
  have e : x.P.G.Adj (pivAt x.P w i) (pivAt x.P w j) := hp.symm ▸ ha.1
  have hedge : i.val + 1 = j.val ∨ j.val + 1 = i.val := hfree.elim
    (fun h => pivot_edge hw h e) (fun h => (pivot_edge hw h e.symm).symm)
  rcases hedge with h | h
  · exact side_ne r (x.P.slot_inj _ _ _ _ _ he (hn j h.symm))
  · exact ha.2 (prev_pred hw i j h hs)

private theorem pivot_inj (hw : x.P.live w) {i j : Fin x.t} (hne : i.val ≠ j.val) :
    pivAt x.P w i ≠ pivAt x.P w j :=
  fun e => hne (congrArg Fin.val (pivAt_inj x.P w (live_to_bareLive x.P w hw) e))

theorem physical_side_same (hw : x.P.live w) (s : Source d x.t) (β : Beta d x.t)
    (I J : Finset x.V) (i : ℕ) (he : ∀ a, (a ∈ I ↔ a ∈ J) ∨
      ∃ j : Fin x.t, j.val ∉ permanents x.P w ∧ a = pivAt x.P w j) :
    (physical x w s β I).z i = (physical x w s β J).z i := by
  funext r
  have ho (k : Fin x.t) (p : Fin (d-1)) :
      let u := slotAt x.P w k (D2.sideSlot (slotL (letterAt w k)) p)
      spinO I u = spinO J u := by
    dsimp only
    cases h : slotAt x.P w k (D2.sideSlot (slotL (letterAt w k)) p) with
    | none => rfl
    | some a =>
      rcases he a with e | ⟨j,hj,rfl⟩
      · simp only [spinO,spinV,e]
      · exact (slot_avoids hw k j p (Or.inr hj) h).elim
  simp only [physical]
  split <;> first | exact ho _ _ | rfl



theorem side_hit (hw : x.P.live w) (s : Source d x.t) (β : Beta d x.t)
    (i b y : Fin x.t) (hb : b.val + 1 = i.val) (hy : y.val = i.val + 1)
    (hi : i.val ∉ permanents x.P w) (I : Finset x.V) (hI : I ⊆ x.P.S) :
    (∃ j, (physical x w s β I).z i.val j = 1) ↔
      ∃ a ∈ I, x.P.G.Adj (pivAt x.P w i) a ∧ ∀ j, a ≠ pivAt x.P w j := by
  let τ : Equiv.Perm (Fin (d-1)) := if i ∈ s.centered then 1 else β i
  let addr (j : Fin (d-1)) := slotAt x.P w i (D2.sideSlot (slotL (letterAt w i)) (τ j))
  have pz (j : Fin (d-1)) : (physical x w s β I).z i.val j = spinO I (addr j) := by
    by_cases h : i ∈ s.centered <;> simp [physical,addr,τ,h]
  constructor
  · rintro ⟨j,hj⟩
    rw [pz] at hj
    cases he : addr j with
    | none => simp [he,spinO] at hj
    | some a =>
      have ha : a ∈ I := by simpa [he,spinO,spinV] using hj
      refine ⟨a,ha,(nbrs hw i b y hb hy τ a (hI ha)).mpr (Or.inr (Or.inr ⟨j,he⟩)),?_⟩
      exact fun k e => slot_avoids hw i k _ (Or.inl hi) (he.trans (congrArg some e))
  · rintro ⟨a,ha,had,hne⟩
    rcases (nbrs hw i b y hb hy τ a (hI ha)).mp had with e|e|⟨j,hj⟩
    · exact (hne b e).elim
    · exact (hne y e).elim
    · change addr j = some a at hj
      exact ⟨j,by simp [pz,hj,spinO,spinV,ha]⟩


/-- A straight run fits as far as the final outward leaf. Only pivots
strictly between the two ends need the permanent-set test. -/
structure Track (x : Instc d) (w : Word d x.t) (dir : Dir) (p n : ℕ) : Prop where
  fits : ∀ j ≤ n+1, along dir p j < x.t
  left : dir = .L → n+1 ≤ p
  free : ∀ j < n, along dir p (j+1) ∉ permanents x.P w

namespace Track

variable {dir : Dir} {p n : ℕ} (h : Track x w dir p n)

def vertex (x : Instc d) (w : Word d x.t) (dir : Dir) (p j : ℕ) :=
  bareVtx x.P w (along dir p j)

include h

theorem at_index {i : ℕ} (hi : i ≤ n+1) :
    vertex x w dir p i = pivAt x.P w ⟨along dir p i,h.fits i hi⟩ :=
  bareVtx_eq_pivAt _ _ _ _

theorem phys (s : Source d x.t) (β : Beta d x.t) (I : Finset x.V) {j : ℕ} (hj : j ≤ n+1) :
    (physical x w s β I).a (along dir p j) = spinV I (vertex x w dir p j) := by
  rw [h.at_index hj]
  simp only [physical,dif_pos (h.fits _ hj)]

theorem inject (hw : x.P.live w) {i j : ℕ} (hi : i ≤ n+1) (hj : j ≤ n+1)
    (hne : i ≠ j) : vertex x w dir p i ≠ vertex x w dir p j := by
  rw [h.at_index hi,h.at_index hj]
  apply pivot_inj hw
  have hl := h.left
  cases dir <;> simp only [along,eq_self,true_implies] at * <;> omega

theorem adjacent (hw : x.P.live w) {i j : ℕ} (hi : i < n) (hj : j < n) :
    x.P.G.Adj (vertex x w dir p (i+1)) (vertex x w dir p (j+1)) ↔
      i+1 = j ∨ j+1 = i := by
  rw [h.at_index (by omega : i+1 ≤ n+1),h.at_index (by omega : j+1 ≤ n+1)]
  have hl := h.left
  constructor
  · intro he
    have e := pivot_edge hw (h.free _ hi) he
    cases dir <;> simp only [along,eq_self,true_implies] at * <;> omega
  · rintro (he|he) <;> cases dir <;> simp only [along,eq_self,true_implies] at *
    · exact (next_adj hw _ _ (by dsimp; omega)).symm
    · exact next_adj hw _ _ (by dsimp; omega)
    · exact next_adj hw _ _ (by dsimp; omega)
    · exact (next_adj hw _ _ (by dsimp; omega)).symm

theorem star (hw : x.P.live w) (s : Source d x.t) (β : Beta d x.t) {i : ℕ} (hi : i < n) :
    Star x.P (vertex x w dir p (i+1)) (physical x w s β)
      (along dir p i) (along dir p (i+1)) (along dir p (i+2)) := by
  rw [h.at_index (by omega : i+1 ≤ n+1)]
  let k (j : ℕ) (hj : j ≤ n+1) : Fin x.t := ⟨along dir p j, h.fits _ hj⟩
  cases dir with
  | R =>
    exact physical_star hw s β (k (i+1) (by omega)) (k i (by omega)) (k (i+2) (by omega))
      (by simp [k,along,Nat.add_assoc]) (by simp [k,along,Nat.add_assoc])
  | L =>
    have hl := h.left rfl
    have e := physical_star hw s β (k (i+1) (by omega)) (k (i+2) (by omega)) (k i (by omega))
      (by simp only [k,along]; omega) (by simp only [k,along]; omega)
    refine ⟨e.free,fun I => ⟨(e.bit I).2.1,(e.bit I).1,(e.bit I).2.2⟩,e.pivot,?_⟩
    intro I hI
    rw [← e.nbrs I hI]
    simp only [Vac,k,mul_comm]

theorem induced (hw : x.P.live w) {k : ℕ} (hk : k ≤ n) :
    InducedPath x.P.G (Path.sites (vertex x w dir p) k) := by
  unfold Path.sites
  constructor
  · apply List.Nodup.map_on _ List.nodup_range
    intro i hi j hj e
    simp only [List.mem_range] at hi hj
    by_contra hn
    exact h.inject hw (i := i+1) (j := j+1) (by omega) (by omega) (by omega) e
  · intro i j hi hj
    simp only [List.length_map,List.length_range] at hi hj
    simp only [List.getElem_map,List.getElem_range]
    exact h.adjacent hw (by omega) (by omega)

theorem omit_sites (hw : x.P.live w) {k j : ℕ} (hk : k ≤ n) (hj : j ≤ n+1)
    (hout : j = 0 ∨ k < j) : vertex x w dir p j ∉ (Path.sites (vertex x w dir p) k).toFinset := by
  simp only [List.mem_toFinset,Path.sites,List.mem_map,List.mem_range]
  rintro ⟨i,hi,e⟩
  exact h.inject hw (i := i+1) (by omega) hj (by omega) e


theorem pattern (hw : x.P.live w) (s : Source d x.t) (β : Beta d x.t)
    {k : ℕ} (hk : k ≤ n) (I : Finset x.V) (hI : I ⊆ x.P.S) :
    Path.spins (along dir p) k (physical x w s β I) =
      sidePat x.P.G (Path.sites (vertex x w dir p) k)
        (vertex x w dir p 0) (vertex x w dir p (k+1))
        (I \ (Path.sites (vertex x w dir p) k).toFinset) := by
  let r (i : ℕ) (hi : i ≤ n+1) : Fin x.t := ⟨along dir p i,h.fits _ hi⟩
  rw [Path.spins,sidePat,Path.sites,List.map_map]
  refine List.map_congr_left fun i hi => ?_
  simp only [List.mem_range] at hi
  have he :
      (∃ j, (physical x w s β I).z (along dir p (i+1)) j = 1) ↔
      ∃ a ∈ I, x.P.G.Adj (vertex x w dir p (i+1)) a ∧ ∀ j, a ≠ pivAt x.P w j := by
    rw [h.at_index (by omega : i+1 ≤ n+1)]
    have hl := h.left
    cases dir with
    | L =>
      specialize hl rfl
      exact side_hit hw s β (r (i+1) (by omega)) (r (i+2) (by omega)) (r i (by omega))
        (by simp only [r,along]; omega) (by simp only [r,along]; omega) (h.free i (by omega)) I hI
    | R =>
      exact side_hit hw s β (r (i+1) (by omega)) (r i (by omega)) (r (i+2) (by omega))
        (by simp [r,along,Nat.add_assoc]) (by simp [r,along,Nat.add_assoc]) (h.free i (by omega)) I hI
  apply decide_eq_decide.mpr
  simp only [he,mem_sdiff,List.mem_toFinset,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨a,ha,e,hn⟩
    have hh (j : ℕ) (hj : j ≤ n+1) : a ≠ vertex x w dir p j := by
      rw [h.at_index hj]
      exact hn _
    exact ⟨a,⟨ha,fun ⟨j,hj,he⟩ => hh (j+1) (by omega) he.symm⟩,e,hh 0 (by omega),
      hh (k+1) (by omega)⟩
  · rintro ⟨a,⟨ha,hout⟩,e,hl,hr⟩
    refine ⟨a,ha,e,?_⟩
    intro j hj
    have hprev : a ≠ vertex x w dir p i := by
      cases i with
      | zero => exact hl
      | succ i => exact fun e => hout ⟨i,by omega,e.symm⟩
    have hnext : a ≠ vertex x w dir p (i+2) := by
      by_cases ht : i+1 = k
      · rwa [show i+2 = k+1 by omega]
      · exact fun e => hout ⟨i+1,by omega,e.symm⟩
    rw [h.at_index (by omega : i+1 ≤ n+1),hj] at e
    have he' := pivot_edge hw (h.free i (by omega)) e
    have hL := h.left
    have en : j.val = along dir p i ∨ j.val = along dir p (i+2) := by
      cases dir <;> simp only [along,eq_self,true_implies] at * <;> omega
    rcases en with en|en
    · apply hprev
      rw [hj,h.at_index (by omega : i ≤ n+1)]
      exact congrArg _ (Fin.ext en)
    · apply hnext
      rw [hj,h.at_index (by omega : i+2 ≤ n+1)]
      exact congrArg _ (Fin.ext en)


/-- A run never reads its internal pivots through the remaining multiplier.
Side spins and all other path spins may be used. -/
def Omits (dir : Dir) (p n : ℕ) (A : Table d) : Prop :=
  ∀ σ τ, σ.z = τ.z →
    (∀ i, (∀ j < n, i ≠ along dir p (j+1)) → σ.a i = τ.a i) → A σ = A τ

theorem sides_fixed (hw : x.P.live w) (s : Source d x.t) (β : Beta d x.t)
    {I J : Finset x.V} (he : ∀ a, (a ∈ I ↔ a ∈ J) ∨
      ∃ j < n, a = vertex x w dir p (j+1)) :
    (physical x w s β I).z = (physical x w s β J).z := by
  funext i
  apply physical_side_same hw
  intro a
  rcases he a with e|⟨j,hj,e⟩
  · exact Or.inl e
  · rw [h.at_index (by omega : j+1 ≤ n+1)] at e
    exact Or.inr ⟨_,h.free _ hj,e⟩

theorem value_fixed (hw : x.P.live w) (s : Source d x.t) (β : Beta d x.t)
    {I J : Finset x.V} (he : ∀ a, (a ∈ I ↔ a ∈ J) ∨
      ∃ j < n, a = vertex x w dir p (j+1)) {A : Table d} (hA : Omits dir p n A) :
    A (physical x w s β I) = A (physical x w s β J) := by
  apply hA _ _ (h.sides_fixed hw s β he)
  intro i hi
  by_cases ht : i < x.t
  · have hh : pivAt x.P w ⟨i,ht⟩ ∈ I ↔ pivAt x.P w ⟨i,ht⟩ ∈ J := by
      rcases he (pivAt x.P w ⟨i,ht⟩) with e|⟨j,hj,e⟩
      · exact e
      · rw [h.at_index (by omega : j+1 ≤ n+1)] at e
        exact (pivot_inj hw (hi j hj) e).elim
    simp only [physical,dif_pos ht,spinV,hh]
  · simp [physical,ht]

theorem clean (hw : x.P.live w) (s : Source d x.t) (β : Beta d x.t)
    {A : Table d} (hA : Omits dir p n A) :
    Path.Clean x.P (physical x w s β) (along dir p) (vertex x w dir p)
      (fun I => A (physical x w s β I)) n := by
  have eq (k : ℕ) (hk : k < n) (I : Finset x.V) (a : x.V) :
      (a ∈ insert (vertex x w dir p (k+1)) I ↔ a ∈ I.erase (vertex x w dir p (k+1))) ∨
      ∃ j < n, a = vertex x w dir p (j+1) := by
    by_cases ha : a = vertex x w dir p (k+1)
    · exact Or.inr ⟨k,hk,ha⟩
    · exact Or.inl (by simp [ha])
  refine ⟨fun _ hk => h.star hw s β hk,
    fun k hk I => h.value_fixed hw s β (eq k hk I) hA,?_⟩
  intro k hk I j hj
  constructor
  · rw [h.phys s β _ (by omega : j ≤ n+1),h.phys s β _ (by omega : j ≤ n+1)]
    have hn := h.inject hw (by omega : j ≤ n+1) (by omega : k+1 ≤ n+1) (by omega)
    simp [spinV,hn]
  · simp only [Spins.blocked,h.sides_fixed hw s β (eq k hk I)]


theorem segment (hw : x.P.live w) (s : Source d x.t) (β : Beta d x.t)
    {A : Table d} (hA : Omits dir p n A) {k : ℕ} (hk : k < n) :
    Path.Segment x.P (physical x w s β) (along dir p) (vertex x w dir p)
      (fun I => A (physical x w s β I)) k := by
  have eq (I : Finset x.V) (a : x.V) :
      (a ∈ I ↔ a ∈ I \ (Path.sites (vertex x w dir p) k).toFinset) ∨
      ∃ j < n, a = vertex x w dir p (j+1) := by
    by_cases ha : a ∈ (Path.sites (vertex x w dir p) k).toFinset
    · simp only [Path.sites,List.mem_toFinset,List.mem_map,List.mem_range] at ha
      obtain ⟨j,hj,e⟩ := ha
      exact Or.inr ⟨j,by omega,e.symm⟩
    · exact Or.inl (by simp [ha])
  refine ⟨h.induced hw hk.le,?_,fun I j hj => h.phys s β I (by omega),
    h.omit_sites hw hk.le (by omega) (Or.inl rfl),h.omit_sites hw hk.le (by omega) (by omega),
    h.pattern hw s β hk.le,fun I => h.value_fixed hw s β (eq I) hA,
    fun I => congrFun (h.sides_fixed hw s β (eq I)) _,?_⟩
  · intro a ha
    simp only [Path.sites,List.mem_map,List.mem_range] at ha
    obtain ⟨j,hj,rfl⟩ := ha
    exact (h.star hw s β (by omega : j < n)).free
  · intro I
    rw [h.phys s β _ (by omega : k+2 ≤ n+1),h.phys s β _ (by omega : k+2 ≤ n+1)]
    simp [spinV,h.omit_sites hw hk.le (by omega : k+2 ≤ n+1) (by omega)]

end Track

end Physical

end CritFPTAS.CA1V2J.P3
end
