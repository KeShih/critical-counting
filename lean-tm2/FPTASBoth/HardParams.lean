import FPTASBoth.HardQuery
import FPTASBoth.Arithmetic
import FPTASBoth.Loop
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat.Sum

/-! The six parameters of the directed hard-core computation. The machine operates
on an ordinary query. Only the loop count, cutoffs and bounded enumeration sizes
are expanded into unary. The remaining parameters are exact binary rationals. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS (AlgConsts PolyQ epsN)
open CritFPTAS.MSA (MSAConsts BoundsK)

namespace FPTASBoth.HardInput.Params

variable {d : ℕ}

/-- The standard natural ceiling on rationals first rounds upward in the integers,
then truncates negative results to zero. -/
theorem ceilPoly :
    ComputableInPolyTime (fun q : ℚ => ⌈q⌉₊) encRat encNat := by
  exact FPTASBoth.Arithmetic.ceilNat

/-- The parameter computation reads only n and m from a query. -/
def fromQuery {B : Type} (f : ℕ → ℕ → B) (q : Query) : B :=
  f q.1.1.1 q.1.1.2.2

theorem nPoly : ComputableInPolyTime (fun q : Query => q.1.1.1) encQuery encUnary := by
  have h : ComputableInPolyTime (fun q : Query => q) encQuery encQuery :=
    ComputableInPolyTime.id'
  exact h.fst'.fst'.fst'

theorem mPoly : ComputableInPolyTime (fun q : Query => q.1.1.2.2) encQuery encUnary := by
  have h : ComputableInPolyTime (fun q : Query => q) encQuery encQuery :=
    ComputableInPolyTime.id'
  exact h.fst'.fst'.snd'.snd'

theorem budgetPoly (C : ℕ) :
    ComputableInPolyTime (fromQuery (fun n m => (n + m + 2) ^ C)) encQuery encUnary :=
  (unary_pow C).comp (unary_add' (unary_add' nPoly mPoly) (const 2))

/-- This certificate remains polynomial even when the precision field of a raw
query is zero. Agreement with f uses positive precision only on actual visits. -/
theorem smallNat {f : ℕ → ℕ → ℕ}
    (hf : ComputableInPolyTime (fromQuery f) encQuery encNat)
    (hb : PolyQ (fun n m => (f n m : ℚ))) :
    Realize encQuery address encUnary (fun a : Visit d => f a.x.n a.x.m) := by
  obtain ⟨D,hD⟩ := hb.le_pow
  refine ⟨_, binary_min_unary' (budgetPoly D) hf, ?_⟩
  intro a
  have h : f a.x.n a.x.m ≤ (a.x.n + a.x.m + 2) ^ D := by
    exact_mod_cast hD a.x.n a.x.m a.precision
  exact min_eq_right h

theorem smallCeil {f : ℕ → ℕ → ℚ}
    (hf : ComputableInPolyTime (fromQuery f) encQuery encRat) (hb : PolyQ f) :
    Realize encQuery address encUnary (fun a : Visit d => ⌈f a.x.n a.x.m⌉₊) :=
  smallNat (f := fun n m => ⌈f n m⌉₊) (ceilPoly.comp hf) (CritFPTAS.AlgConsts.poly_ceil hb)

abbrev Args := ℚ × ℚ × ℚ × ℚ × ℚ × ℕ

abbrev encodeWith (e : ℕ ↪ List Bool) : Args ↪ List Bool :=
  encProd encRat (encProd encRat (encProd encRat (encProd encRat (encProd encRat e))))

abbrev encArgs := encodeWith encUnary

def args (c : AlgConsts) (d n m : ℕ) : Args :=
  (c.s d n (epsN m), c.R d n (epsN m), c.gamma d n (epsN m),
    c.etaLT d n (epsN m), c.etaCT d n (epsN m), c.steps d n (epsN m))

theorem nRatPoly :
    ComputableInPolyTime (fun q : Query => (q.1.1.1 : ℚ)) encQuery encRat :=
  rat_natCast.comp (unary_to_binary.comp nPoly)

set_option maxHeartbeats 1600000 in
/-- All six fields are computed on every raw query. In this first pass even
the iteration count has a binary result, so no magnitude bound is needed. -/
theorem argsBinary (c : AlgConsts) (d : ℕ) :
    ComputableInPolyTime (fromQuery (args c d)) encQuery (encodeWith encNat) := by
  have hn := rat_add' nRatPoly (const 1)
  have hε : ComputableInPolyTime (fun q : Query => epsN q.1.1.2.2) encQuery encRat :=
    rat_inv' (rat_natCast.comp (unary_to_binary.comp mPoly))
  have hM : ComputableInPolyTime (fun q : Query => c.M d q.1.1.1) encQuery encRat := by
    refine (rat_mul' (const (c.κM d)) (rat_pow' hn (const 2))).of_enc_eq ?_
    intro q
    exact congrArg encRat (c.M_eq (d := d) q.1.1.1)
  have hη : ComputableInPolyTime (fromQuery (fun n m => c.eta d n (epsN m)))
      encQuery encRat :=
    rat_div' hε (rat_mul' (const 2) hM)
  have hδ : ComputableInPolyTime (fromQuery (fun n m => c.delta d n (epsN m)))
      encQuery encRat :=
    rat_min.comp ((const 1).prod (rat_div' (rat_pow' hη (const 2)) (const 2)))
  have hs : ComputableInPolyTime (fromQuery (fun n m => c.s d n (epsN m)))
      encQuery encRat :=
    rat_min.comp ((const (1 / 4 : ℚ)).prod (rat_div' hη (rat_mul' (const 2)
      (rat_add' (rat_mul' (const (c.Cf : ℚ)) hn) (const 1)))))
  have hR : ComputableInPolyTime (fromQuery (fun n m => c.R d n (epsN m)))
      encQuery encRat :=
    rat_pow' (rat_div' (rat_add' (rat_mul' (const 2) nRatPoly) (const 2)) hs) (const c.Cg)
  have hB : ComputableInPolyTime (fromQuery (fun n m => c.B d n (epsN m)))
      encQuery encRat :=
    rat_mul' (rat_mul' (rat_mul' (const 3) hn) hR) (const (c.Kop : ℚ))
  have hB2 := rat_pow' hB (const 2)
  have hγ : ComputableInPolyTime (fromQuery (fun n m => c.gamma d n (epsN m)))
      encQuery encRat :=
    rat_div' hδ (rat_mul' (const (8 * (c.Kop : ℚ) ^ 2)) hB2)
  have hξ : ComputableInPolyTime (fromQuery (fun n m => c.xi d n (epsN m)))
      encQuery encRat :=
    rat_div' (rat_mul' hγ hδ)
      (rat_mul' (rat_mul' (const 16) hB) (const (c.Kop : ℚ)))
  have hL : ComputableInPolyTime (fromQuery (fun n m => c.etaLT d n (epsN m)))
      encQuery encRat :=
    rat_div' hδ (rat_mul' (rat_mul' (const 48) hR) hn)
  have hC : ComputableInPolyTime (fromQuery (fun n m => c.etaCT d n (epsN m)))
      encQuery encRat :=
    rat_div' hξ (rat_mul' (rat_mul' (const 2) hR) hn)
  have hT : ComputableInPolyTime (fromQuery (fun n m => c.steps d n (epsN m)))
      encQuery encNat :=
    ceilPoly.comp (rat_div' (rat_div' (rat_mul' (const 8) hB2) (rat_mul' (const 5) hδ)) hγ)
  exact hs.prod (hR.prod (hγ.prod (hL.prod (hC.prod hT))))

/-- A count usable directly by Realize.trace. -/
theorem stepsUnary (K : MSAConsts d) (hk : BoundsK CritFPTAS.MSATab.tabQ K) :
    Realize encQuery address encUnary (fun a : Visit d => K.c.steps d a.x.n (epsN a.x.m)) :=
  smallNat (f := fun n m => K.c.steps d n (epsN m))
    (argsBinary K.c d).snd'.snd'.snd'.snd'.snd'
    (K.c.poly_steps K.hd hk.2.1 hk.1)

theorem argsUnary (K : MSAConsts d) (hk : BoundsK CritFPTAS.MSATab.tabQ K) :
    Realize encQuery address encArgs (fun a : Visit d => args K.c d a.x.n a.x.m) := by
  have h := argsBinary K.c d
  obtain ⟨t,ht,he⟩ := stepsUnary K hk
  refine ⟨_,h.fst'.prod (h.snd'.fst'.prod (h.snd'.snd'.fst'.prod
    (h.snd'.snd'.snd'.fst'.prod (h.snd'.snd'.snd'.snd'.fst'.prod ht)))),?_⟩
  intro a
  exact congrArg (fun j => (K.c.s d a.x.n (epsN a.x.m), K.c.R d a.x.n (epsN a.x.m),
    K.c.gamma d a.x.n (epsN a.x.m), K.c.etaLT d a.x.n (epsN a.x.m),
    K.c.etaCT d a.x.n (epsN a.x.m), j)) (he a)

/-- The exact tuple passed to runCoreM by zhatRunM. -/
def actual (K : MSAConsts d) (a : Visit d) : Args :=
  (CritFPTAS.MSARun.algParM K.c d a.x.n (epsN a.x.m)).val

theorem actualRealize (K : MSAConsts d) (hk : BoundsK CritFPTAS.MSATab.tabQ K) :
    Realize encQuery address encArgs (actual K) := by
  obtain ⟨p,hp,he⟩ := argsUnary K hk
  refine ⟨p,hp,fun a => ?_⟩
  exact (he a).trans (CritFPTAS.MSARun.algParM_val K.c d a.x.n (epsN a.x.m)).symm

/-- Explicit magnitudes needed to size the two inner procedures and the scaled
iterate. The two accuracies include their extra factor n+1. -/
theorem magnitudes (K : MSAConsts d) (hk : BoundsK CritFPTAS.MSATab.tabQ K) :
    Realize encQuery address (encProd encUnary (encProd encUnary encUnary))
      (fun a : Visit d => (⌈K.c.R d a.x.n (epsN a.x.m)⌉₊,
        ⌈(K.c.etaLT d a.x.n (epsN a.x.m))⁻¹⌉₊, ⌈(K.c.etaCT d a.x.n (epsN a.x.m))⁻¹⌉₊)) := by
  have h := argsBinary K.c d
  have hr := smallCeil (d := d) (f := fun n m => K.c.R d n (epsN m))
    h.snd'.fst' (K.c.poly_R K.hd hk.2.1)
  have hl := smallCeil (d := d) (f := fun n m => (K.c.etaLT d n (epsN m))⁻¹)
    (rat_inv' h.snd'.snd'.snd'.fst') (K.c.poly_etaLTInv K.hd hk.2.1)
  have hc := smallCeil (d := d) (f := fun n m => (K.c.etaCT d n (epsN m))⁻¹)
    (rat_inv' h.snd'.snd'.snd'.snd'.fst') (K.c.poly_etaCTInv K.hd hk.2.1)
  exact hr.pair (hl.pair hc)

theorem argsSize (K : MSAConsts d) (hk : BoundsK CritFPTAS.MSATab.tabQ K) :
    ∃ P : Polynomial ℕ, ∀ a : Visit d,
      (encArgs (actual K a)).length ≤ P.eval (encQuery (address a)).length := by
  obtain ⟨p,hp,he⟩ := actualRealize K hk
  obtain ⟨P,hP⟩ := hp.polyBounded_length.exists_polynomial
  refine ⟨P, fun a => ?_⟩
  rw [← he a]
  exact hP (address a)

/-! Table cutoffs use the logarithm of the scale before taking its fixed power.
Keeping this intermediate quantity separate also covers Cg = 0. -/

def scale (c : AlgConsts) (d n m : ℕ) : ℚ :=
  (2 * (n : ℚ) + 2) / c.s d n (epsN m)

theorem scalePoly (c : AlgConsts) (d : ℕ) :
    ComputableInPolyTime (fromQuery (scale c d)) encQuery encRat :=
  rat_div' (rat_add' (rat_mul' (const 2) nRatPoly) (const 2)) (argsBinary c d).fst'

theorem scaleUnary (K : MSAConsts d) (hk : BoundsK CritFPTAS.MSATab.tabQ K) :
    Realize encQuery address encUnary
      (fun a : Visit d => ⌈scale K.c d a.x.n a.x.m⌉₊) := by
  refine smallCeil (f := scale K.c d) (scalePoly K.c d) ?_
  refine ((CritFPTAS.PolyQ.nsucc.smul (show (0 : ℚ) ≤ 2 by norm_num)).mul
    (K.c.poly_sInv K.hd hk.2.1)).congr ?_
  intro n m _
  rw [scale, div_eq_mul_inv]
  ring

def cutoff (K : MSAConsts d) (a : Visit d) : ℕ :=
  CritFPTAS.MSATab.kOf K.tp a.x.n (K.c.s d a.x.n (epsN a.x.m))

/-- Compute the same k as kOfM, and the depths H and Q used by both
tabRowM and tabLawM. This does not need the scale in unary. -/
theorem tableDepths (K : MSAConsts d) :
    Realize encQuery address (encProd encUnary (encProd encUnary encUnary))
      (fun a : Visit d =>
        ((CritFPTAS.MSATab.kOfM K.tp a.x.n (K.c.s d a.x.n (epsN a.x.m))).val,
          K.tp.CH * cutoff K a, K.tp.CQ * cutoff K a)) := by
  have hlog := binary_clog_two.comp (ceilPoly.comp (scalePoly K.c d))
  have h := unary_add' (unary_mul' (const K.tp.X) (unary_add' hlog (const 1))) (const K.tp.Cv)
  exact ⟨_,h.prod ((unary_mul' (const K.tp.CH) h).prod
    (unary_mul' (const K.tp.CQ) h)),fun _ => rfl⟩

private theorem powCut (b x v j : ℕ) :
    (b ^ j * b) ^ x * b ^ v = b ^ (x * (j + 1) + v) := by
  rw [pow_add, Nat.mul_comm x, pow_mul, pow_succ]

/-- A variable number of digits in a fixed alphabet. In particular the size
of the full space of candidate words is polynomial even before filtering. -/
theorem cutoffPower (K : MSAConsts d) (hk : BoundsK CritFPTAS.MSATab.tabQ K) (b : ℕ) :
    Realize encQuery address encUnary (fun a : Visit d => b ^ cutoff K a) := by
  obtain ⟨s,hs,he⟩ := scaleUnary K hk
  have ht := unary_pow_clog_const hs b 2
  have hu := unary_mul' ((unary_pow K.tp.X).comp (unary_mul' ht (const b)))
    (const (b ^ K.tp.Cv))
  refine ⟨_, hu, ?_⟩
  intro a
  change (b ^ Nat.clog 2 (s (address a)) * b) ^ K.tp.X * b ^ K.tp.Cv = b ^ cutoff K a
  rw [powCut, he a] <;> rfl

/-- Taking coeff = tp.CH or tp.CQ produces the counts for the two table
depths. Each coefficient, offset and alphabet size precedes the input. -/
theorem wordCount (K : MSAConsts d) (hk : BoundsK CritFPTAS.MSATab.tabQ K)
    (b coeff offset : ℕ) :
    Realize encQuery address encUnary
      (fun a : Visit d => b ^ (coeff * cutoff K a + offset)) := by
  obtain ⟨p,hp,he⟩ := cutoffPower K hk b
  refine ⟨_, unary_mul' ((unary_pow coeff).comp hp) (const (b ^ offset)), ?_⟩
  intro a
  change p (address a) ^ coeff * b ^ offset = b ^ (coeff * cutoff K a + offset)
  rw [he a, pow_add, Nat.mul_comm coeff, pow_mul]

/-- A list suitable for the indexed map in Realize.map. -/
theorem wordIndices (K : MSAConsts d) (hk : BoundsK CritFPTAS.MSATab.tabQ K)
    (b coeff offset : ℕ) :
    Realize encQuery address (encList encUnary)
      (fun a : Visit d => List.range (b ^ (coeff * cutoff K a + offset))) :=
  (wordCount K hk b coeff offset).post ComputableInPolyTime.range

/-- For state length estimates the size bound is uniform in the query. -/
theorem wordBudget (K : MSAConsts d) (hk : BoundsK CritFPTAS.MSATab.tabQ K)
    (b coeff offset : ℕ) :
    ∃ P : Polynomial ℕ, ∀ a : Visit d,
      b ^ (coeff * cutoff K a + offset) ≤ P.eval (encQuery (address a)).length := by
  obtain ⟨p,hp,he⟩ := wordCount K hk b coeff offset
  obtain ⟨P,hP⟩ := hp.polyBounded_length.exists_polynomial
  refine ⟨P, fun a => ?_⟩
  simpa only [encUnary_apply, List.length_replicate, he a] using hP (address a)

/-! Composition interfaces. The remaining step implementation and the bound on
its encoded states are explicit premises of fwTrace. -/

theorem fwTrace (K : MSAConsts d) (hk : BoundsK CritFPTAS.MSATab.tabQ K)
    {S : Type} {eS : S ↪ List Bool} (state : Visit d → ℕ → S)
    (h₀ : Realize encQuery address eS (fun a => state a 0))
    (hnext : Realize (encProd encQuery eS)
      (fun z : {z : Visit d × ℕ // z.2 < K.c.steps d z.1.x.n (epsN z.1.x.m)} =>
        (address z.val.1, state z.val.1 z.val.2))
      eS (fun z => state z.val.1 (z.val.2 + 1)))
    (C : ℕ) (hsize : ∀ (a : Visit d) (i : ℕ), i ≤ K.c.steps d a.x.n (epsN a.x.m) →
      (eS (state a i)).length ≤ (a.x.n + a.x.m + 2) ^ C) :
    Realize encQuery address eS
      (fun a => state a (K.c.steps d a.x.n (epsN a.x.m))) := by
  obtain ⟨P,hP⟩ := (budgetPoly C).polyBounded_length.exists_polynomial
  refine Realize.trace (state := state) (stepsUnary K hk) h₀ hnext P ?_
  intro a i hi
  refine (hsize a i hi).trans ?_
  simpa only [encUnary_apply, List.length_replicate, fromQuery, address, data] using
    hP (address a)

def afterParams (K : MSAConsts d) (a : Visit d) (pr : Args) : ℚ :=
  (CritFPTAS.MSARun.runCoreM K (Fin a.x.n) (problem a) (List.finRange a.x.n)
    (fun _ => List.mem_finRange _) a.x.n (problem a).S.card
    pr.1 pr.2.1 pr.2.2.1 pr.2.2.2.1 pr.2.2.2.2.1 pr.2.2.2.2.2).val

theorem estimate_eq_afterParams (K : MSAConsts d) (a : Visit d) :
    estimate K a = afterParams K a (actual K a) := by
  rw [← execution_val, execution, Fintype.card_fin, CritFPTAS.MSARun.zhatRunM,
    CriticalCounting.Ising.Cost.TimeM.val_bind] <;> rfl

/-- The remaining runCoreM implementation may use the six encoded fields
alongside the query. Its certificate is a separate obligation. -/
theorem estimate_of_afterParams (K : MSAConsts d) (hk : BoundsK CritFPTAS.MSATab.tabQ K)
    (hrun : Realize (encProd encQuery encArgs) (fun a => (address a,actual K a))
      encRat (fun a => afterParams K a (actual K a))) :
    Realize encQuery address encRat (estimate K) := by
  have heq : estimate K = fun a => afterParams K a (actual K a) :=
    funext (estimate_eq_afterParams K)
  rw [heq]
  exact (actualRealize K hk).bind hrun

#print axioms ceilPoly
#print axioms nPoly
#print axioms mPoly
#print axioms budgetPoly
#print axioms smallNat
#print axioms smallCeil
#print axioms nRatPoly
#print axioms argsBinary
#print axioms stepsUnary
#print axioms argsUnary
#print axioms actualRealize
#print axioms magnitudes
#print axioms argsSize
#print axioms scalePoly
#print axioms scaleUnary
#print axioms tableDepths
#print axioms cutoffPower
#print axioms wordCount
#print axioms wordIndices
#print axioms wordBudget
#print axioms fwTrace
#print axioms estimate_eq_afterParams
#print axioms estimate_of_afterParams

end FPTASBoth.HardInput.Params
