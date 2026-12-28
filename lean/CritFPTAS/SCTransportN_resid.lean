import CritFPTAS.SCTransportN_res

/-!
# SC-TRANSPORT-A node [RESID] `resolv_identity`: proof

Statement verbatim the frozen node `SCTransport.resolv_identity` (here `resolv_identity_proof`).
Source: transport.md §1 (proof of (Q2)) "`sR_s = (s/u)uR_u + (1−s/u)sR_s uR_u`"; G2-check S5
"`R_u − R_s = (s−u) R_u R_s`". Uses only [RES] (`SCTransportN_res`, sorry-free).
-/

namespace CritFPTAS
namespace SCTransport

open Matrix

/-- **[RESID]** (proof of the frozen node `resolv_identity`). -/
theorem resolv_identity_proof {d : ℕ} (hd : 2 ≤ d) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1) {u s : ℝ}
    (hu : 0 < u) (hs : 0 < s) :
    resolv G d u - resolv G d s = (s - u) • (resolv G d u * resolv G d s) := by
  obtain ⟨-, -, -, -, -, -, hSMu⟩ := resolv_basic_proof hd G hdeg hu
  obtain ⟨-, -, -, -, -, hMSs, -⟩ := resolv_basic_proof hd G hdeg hs
  set P := SCGen.holdP0 G d
  have hdiff : ((1 + s) • (1 : Matrix V V ℝ) - P) - ((1 + u) • (1 : Matrix V V ℝ) - P) =
      (s - u) • (1 : Matrix V V ℝ) := by
    rw [sub_sub_sub_cancel_right, ← sub_smul]
    congr 1; ring
  calc resolv G d u - resolv G d s
      = resolv G d u * (((1 + s) • (1 : Matrix V V ℝ) - P) * resolv G d s) -
          (resolv G d u * ((1 + u) • (1 : Matrix V V ℝ) - P)) * resolv G d s := by
        rw [hMSs, hSMu, Matrix.mul_one, Matrix.one_mul]
    _ = resolv G d u * ((((1 + s) • (1 : Matrix V V ℝ) - P) -
          ((1 + u) • (1 : Matrix V V ℝ) - P)) * resolv G d s) := by
        rw [Matrix.mul_assoc, ← Matrix.mul_sub, ← Matrix.sub_mul]
    _ = (s - u) • (resolv G d u * resolv G d s) := by
        rw [hdiff, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]

end SCTransport
end CritFPTAS
