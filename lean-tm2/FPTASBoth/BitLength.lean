import CriticalCounting.Ising.Cost.TimeM
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial

/-! Both algorithm libraries use `CriticalCounting.Ising.Cost.sizeQ`. These
bounds charge the sign bit and every delimiter in the actual Frontier data.
They apply to intermediate values independently of any choice of machine. -/

open CriticalCounting.Ising.Cost Turing.MultiTapeTM
namespace FPTASBoth.BitLength

theorem binary (n : ℕ) : (encNat n).length = sizeN n := by
  rw [encNat_apply, Nat.size_eq_bits_len, sizeN]

theorem signed (z : ℤ) : (encIntBin z).length = sizeN z.natAbs + 1 :=
  length_encIntBin z

theorem rational (q : ℚ) :
    (encRat q).length = sizeQ q + sizeN q.num.natAbs + 3 := by
  rw [length_encRat, sizeQ, sizeN]
  omega

/-- Both endpoints are attained, including by zero. -/
theorem bounds (q : ℚ) :
    sizeQ q + 3 ≤ (encRat q).length ∧ (encRat q).length ≤ 2 * sizeQ q + 2 := by
  have := size_den_pos q
  rw [length_encRat, sizeQ]
  omega

theorem of_size {q : ℚ} {b : ℕ} (h : sizeQ q ≤ b) :
    (encRat q).length ≤ 2 * b + 2 :=
  (bounds q).2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h) 2)

theorem of_clear {q : ℚ} {D : ℕ} {z : ℤ} (hD : 0 < D) (h : q * D = z) :
    (encRat q).length ≤ 2 * sizeN z.natAbs + sizeN D + 3 := by
  obtain ⟨hd,hn⟩ := clear_le hD h
  exact length_encRat_le q hn hd

theorem pair (a b : ℚ) :
    (encProd encRat encRat (a,b)).length ≤ 4 * sizeQ a + 2 * sizeQ b + 7 := by
  have ha := (bounds a).2
  have hb := (bounds b).2
  simp only [length_encProd]
  omega

/-- One framed list with a per-entry cap, with no assumptions about ordering. -/
theorem framed {α : Type} (enc : α ↪ List Bool) {l : List α} {n b : ℕ}
    (hl : l.length ≤ n) (h : ∀ a ∈ l, (enc a).length ≤ b) :
    (encList enc l).length ≤ n * (2 * b + 1) :=
  (length_encList_le enc l h).trans (Nat.mul_le_mul_right _ hl)

theorem vector {l : List ℚ} {n b : ℕ}
    (hl : l.length ≤ n) (h : ∀ q ∈ l, sizeQ q ≤ b) :
    (encList encRat l).length ≤ n * (4 * b + 5) := by
  have he : 4 * b + 5 = 2 * (2 * b + 2) + 1 := by omega
  rw [he]
  exact framed encRat hl (fun q hq => of_size (h q hq))

theorem matrix {l : List (List ℚ)} {m n b : ℕ}
    (hl : l.length ≤ m) (hr : ∀ r ∈ l, r.length ≤ n)
    (h : ∀ r ∈ l, ∀ q ∈ r, sizeQ q ≤ b) :
    (encRatMatrixRows l).length ≤ m * (2 * (n * (4 * b + 5)) + 1) :=
  framed (encList encRat) hl (fun r hmem => vector (hr r hmem) (h r hmem))

/-- For signed mixtures the coefficient contributes one rational and the
support has at most `k` atoms, each of encoded length at most `a`. -/
theorem mixture {α : Type} (enc : α ↪ List Bool)
    {l : List (ℚ × List α)} {m k a b : ℕ} (hl : l.length ≤ m)
    (hw : ∀ p ∈ l, sizeQ p.1 ≤ b) (hs : ∀ p ∈ l, p.2.length ≤ k)
    (ha : ∀ p ∈ l, ∀ x ∈ p.2, (enc x).length ≤ a) :
    (encList (encProd encRat (encList enc)) l).length ≤
      m * (2 * (4 * b + 5 + k * (2 * a + 1)) + 1) := by
  apply framed _ hl
  intro p hp
  have hq := of_size (hw p hp)
  have ht := framed enc (hs p hp) (ha p hp)
  rw [length_encProd]
  omega

/-- The same bound works for every partial product whose factors come from
the specified list, with its actual number of factors. -/
theorem map_prod {α : Type} (l : List α) (f : α → ℚ) {b : ℕ}
    (h : ∀ x ∈ l, sizeQ (f x) ≤ b) :
    sizeQ (l.map f).prod ≤ l.length * b + 2 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self ..)
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    rw [List.map_cons, List.prod_cons, List.length_cons, Nat.succ_mul]
    exact (sizeQ_mul_le _ _).trans (by omega)

section Bounds
variable {E : Type*} {L B N M : E → ℕ}

theorem rational_poly {q : E → ℚ} (hb : PolyBounded L B)
    (hq : ∀ x, sizeQ (q x) ≤ B x) :
    PolyBounded L (fun x => (encRat (q x)).length) :=
  (((PolyBounded.const 2).mul hb).add (.const 2)).mono (fun x => of_size (hq x))

theorem rational_poly_iff (q : E → ℚ) :
    PolyBounded L (fun x => (encRat (q x)).length) ↔
      PolyBounded L (fun x => sizeQ (q x)) := by
  constructor
  · intro h
    exact h.mono fun x => (Nat.le_add_right _ 3).trans (bounds (q x)).1
  · intro h
    exact rational_poly h (fun _ => le_rfl)

theorem vector_poly {l : E → List ℚ} (hn : PolyBounded L N) (hb : PolyBounded L B)
    (hl : ∀ x, (l x).length ≤ N x)
    (h : ∀ x, ∀ q ∈ l x, sizeQ q ≤ B x) :
    PolyBounded L (fun x => (encList encRat (l x)).length) :=
  (hn.mul (((PolyBounded.const 4).mul hb).add (.const 5))).mono
    (fun x => vector (hl x) (h x))

theorem matrix_poly {l : E → List (List ℚ)}
    (hm : PolyBounded L M) (hn : PolyBounded L N) (hb : PolyBounded L B)
    (hl : ∀ x, (l x).length ≤ M x)
    (hr : ∀ x, ∀ r ∈ l x, r.length ≤ N x)
    (h : ∀ x, ∀ r ∈ l x, ∀ q ∈ r, sizeQ q ≤ B x) :
    PolyBounded L (fun x => (encRatMatrixRows (l x)).length) := by
  have hv := hn.mul (((PolyBounded.const 4).mul hb).add (.const 5))
  exact (hm.mul (((PolyBounded.const 2).mul hv).add (.const 1))).mono
    (fun x => matrix (hl x) (hr x) (h x))

end Bounds
end FPTASBoth.BitLength

