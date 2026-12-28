import CritFPTAS.CA1V2_P22K_B1_cx_Encoder
import CritFPTAS.CA1V2_P22K_Rows_cx

/-! P22, packets.md §3. The level order of D11 pays the low-grade schedule and its rows. -/

namespace CritFPTAS.CA1V2J.P22.K

theorem B1.full_spelling : B1.CX.Encoder.Full D11.spelling :=
  B1.CX.Encoder.full_byPrice

theorem B1.pieceB1_proof : B2.PieceB1 :=
  B1.CX.Encoder.pieceB1_of_full B1.full_spelling

theorem pieceB_proof : PieceB :=
  B2.pieceB_of_B1_cx B1.pieceB1_proof

end CritFPTAS.CA1V2J.P22.K
