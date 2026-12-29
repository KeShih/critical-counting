import CritFPTAS.CA1V2_P21_Path
import CritFPTAS.CA1V2_D9

/-!
# P12. Counting the actual sources

Change the order of summation on isolated D9 fibres. Keep every
occurrence from the D3 path and D4 split, but pay only one numerical
name per occurrence. The only conversion to a finite set uses the
duplicate-free recipe and path enumeration of P21.Path.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P12
open Finset AH CA2 ReadoutAsm P21.Path
variable {d t : ℕ} (L : Plan d) (p : Par) (x : Instc d)
set_option maxHeartbeats 600000

open Classical in
def atName (B : Finset (Name L p x)) (f : Name L p x → Part d x.t → ℝ)
    (I : Part d x.t) : ℝ :=
  if h : ∃ n ∈ B, D9.fits L p x n I then f h.choose I else 0

theorem fits_unique {n n' : Name L p x} {I : Part d x.t}
    (h : D9.fits L p x n I) (h' : D9.fits L p x n' I) : n = n' :=
  Subtype.ext (h.2.2.1.symm.trans h'.2.2.1)

theorem sum_names (B : Finset (Name L p x)) (f : Name L p x → Part d x.t → ℝ) :
    (∑ n ∈ B, ∑ i : Fin (fiber L p x n).length, f n ((fiber L p x n).get i)) =
      ((D9.singles L p x).map (atName L p x B f)).sum := by
  classical
  have he (n : Name L p x) (l : List (Part d x.t)) :
      (∑ i : Fin l.length, f n (l.get i)) = (l.map (f n)).sum := by
    rw [← List.sum_ofFn,← List.ofFn_getElem_eq_map]
    rfl
  simp_rw [he]
  unfold fiber
  generalize D9.singles L p x = l
  induction l with
  | nil => simp
  | cons I l ih =>
    have hc (n) :
        ((List.filter (fun v => decide (D9.fits L p x n v)) (I :: l)).map (f n)).sum =
          (if D9.fits L p x n I then f n I else 0) +
          ((List.filter (fun v => decide (D9.fits L p x n v)) l).map (f n)).sum := by
      by_cases h : D9.fits L p x n I <;> simp [h]
    simp_rw [hc]
    rw [sum_add_distrib,ih,List.map_cons,List.sum_cons]
    congr 1
    unfold atName
    split
    · rename_i h
      rw [sum_eq_single_of_mem h.choose h.choose_spec.1,if_pos h.choose_spec.2]
      intro j _ hj
      exact if_neg fun hj' => hj (fits_unique L p x hj' h.choose_spec.2)
    · rename_i h
      exact sum_eq_zero fun n hn => if_neg fun hf => h ⟨n,hn,hf⟩

def pieceValue (F : Part d t → ℝ) : List (Part d t) → ℝ
  | [I] => F I
  | _ => 0

open Classical in
theorem sum_paths (B : Finset (Name L p x)) (f : Name L p x → Part d x.t → ℝ) :
    (∑ n ∈ B, ∑ i : Fin (fiber L p x n).length, f n ((fiber L p x n).get i)) =
      ∑ i ∈ (indices L p x ∅).toFinset, ((split L p x (replayAt L p x ∅ i)).map
        (pieceValue (atName L p x B f))).sum := by
  rw [sum_names,D9.singles]
  trans (((finals L p x ∅).flatMap (split L p x)).map
    (pieceValue (atName L p x B f))).sum
  · generalize (finals L p x ∅).flatMap (split L p x) = cs
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      rcases c with _ | ⟨I,_ | ⟨J,l⟩⟩ <;> simp [pieceValue,ih]
  rw [finals_eq,List.sum_toFinset _ (indices_nd L p x ∅)]
  generalize indices L p x ∅ = is
  induction is with
  | nil => rfl
  | cons a is ih =>
    rw [List.map_cons,List.flatMap_cons,List.map_append,List.sum_append,
      List.map_cons,List.sum_cons,ih]

end CritFPTAS.CA1V2J.P12
end
