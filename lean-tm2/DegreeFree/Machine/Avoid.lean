import DegreeFree.Machine.Count

/-! A polynomial-time procedure for each Gram avoidance query. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CriticalCounting.Threshold.Spin

namespace FPTASBoth.Ising.Uniform

def clearSuffix (x : Input) (e : ℕ) (l : List ℕ) : Bool :=
  (List.range x.2.1.length).all fun i => decide (i < e) || !(decide (i ∈ l))

theorem clearSuffix_iff (x : Input) (e : ℕ) (l : List ℕ) :
    clearSuffix x e l = true ↔ Disjoint (before x.2.1.length e)ᶜ (avoidSet x l) := by
  simp only [clearSuffix,List.all_eq_true,List.mem_range,Bool.or_eq_true,decide_eq_true_eq,
    Bool.not_eq_true',decide_eq_false_iff_not,Finset.disjoint_left,Finset.mem_compl,before,
    avoidSet,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · exact fun h i hi => (h i.val i.isLt).resolve_left hi
  · intro h i hi
    exact or_iff_not_imp_left.mpr (h (a := ⟨i,hi⟩))

section Poly
variable {A : Type} {ea : A ↪ List Bool} {x : A → Input} {e : A → ℕ} {l : A → List ℕ}

theorem clearSuffix_poly (hx : ComputableInPolyTime x ea encInput)
    (he : ComputableInPolyTime e ea encUnary)
    (hl : ComputableInPolyTime l ea (encList encUnary)) :
    ComputableInPolyTime (fun p => clearSuffix (x p) (e p) (l p)) ea encBool := by
  have hp := ComputableInPolyTime.fst ea encUnary
  have hi := ComputableInPolyTime.snd ea encUnary
  have ht := bool_or' (unary_lt' hi (he.comp hp)) (bool_not.comp (decide_mem (hl.comp hp) hi))
  exact allWith ht id' (ComputableInPolyTime.range.comp (length_list' (rows_poly.comp hx)))

end Poly

structure Engine where
  solve : CountData → Numbers
  poly : ComputableInPolyTime solve encCount encNumbers
  exact_count : ∀ c : Counter, solve c.data = c.tape c.h

theorem engine_exists : Nonempty Engine := by
  obtain ⟨p,hp,he⟩ := Counter.realize
  exact ⟨⟨p,hp,he⟩⟩

namespace Engine
variable (E : Engine)

def avoid (x : Input) (e : ℕ) (b : Addr) (h : ℕ) (l : List ℕ) : ℚ :=
  if clearSuffix x e l then
    ((group 0 x (E.solve (x,b,l,h)) (e,true)).sum:ℚ) / (((block x)^2)^(h+1):ℕ)
  else 0

theorem avoid_eq (x : Input) (e : Ix x) (b : Cell x) (h : ℕ) (l : List ℕ) :
    E.avoid x e.val (addr b) h l =
      (layout x).avoid (e,true) (before _ e.val)ᶜ b h (avoidSet x l) := by
  let c : Counter := ⟨x,b,l,h⟩
  have he : E.solve (x,addr b,l,h) = c.tape h := E.exact_count c
  have hg : (group 0 x (c.tape h) (e.val,true)).sum =
      (layout x).numerator (e,true) b (avoidSet x l) h := by
    rw [Layout.numerator,List.ofFn_eq_map]
    exact congrArg List.sum (group_eq id 0 x (c.vector h) (e,true))
  simp only [avoid,he,Layout.avoid,clearSuffix_iff,hg]

theorem avoid_poly {A : Type} {ea : A ↪ List Bool} {x : A → Input} {e h : A → ℕ}
    {b : A → Addr} {l : A → List ℕ} (hx : ComputableInPolyTime x ea encInput)
    (he : ComputableInPolyTime e ea encUnary) (hb : ComputableInPolyTime b ea encAddr)
    (hh : ComputableInPolyTime h ea encUnary) (hl : ComputableInPolyTime l ea (encList encUnary)) :
    ComputableInPolyTime (fun p => E.avoid (x p) (e p) (b p) (h p) (l p)) ea encRat := by
  have ht := E.poly.comp (hx.prod (hb.prod (hl.prod hh)))
  have hg := group_poly 0 hx ht (he.prod (const true))
  have hn := rat_natCast.comp (binary_sum.comp hg)
  have hd := binary_pow' (unary_to_binary.comp ((unary_pow 2).comp (block_poly.comp hx)))
    (unary_add' hh (const 1))
  exact ComputableInPolyTime.ite (clearSuffix_poly hx he hl)
    (rat_div' hn (rat_natCast.comp hd)) (const 0)

#print axioms avoid_poly
end Engine
end FPTASBoth.Ising.Uniform
