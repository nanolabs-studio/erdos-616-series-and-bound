module

public import PivotSeriesPart4
import all PivotSeriesPart4

namespace Nano.Pivots
open Finset
set_option maxRecDepth 30000
set_option maxHeartbeats 60000000
variable {α : Type} [DecidableEq α] {F : Finset (Finset α)} {ι : ℕ}

public def case16n4q1 : SourceP := .link 19 [11,13,12,17,15,14,16] false
public def case16n4q3 : SourceP := .link 20 [6,9,17,15,7,16] false
public def case16n4q7 : SourceP := .link 22 [2,9,12,17,7,14,3] false
public def case16n4q11 : SourceP := .link 24 [0,15,7,14,16,5,3] false
public def case16n4q13 : SourceP := .link 25 [17,15,16] false
public def case16n4q14 : SourceP := .link 25 [17,15,16] true
public def case16n4q16 : SourceP := .rule (.triangle (.old 522240) (.old 493504) .latest)
public def case16n4q17 : SourceP := .rule (.outside (.old 522240) (.old 493504) .latest)
public def case16n4q22 : SourceP := .link 26 [13,14] false
public def case16n4q23 : SourceP := .link 26 [13,14] true
public def case16n4q25 : SourceP := .rule (.triangle (.old 522240) (.old 288560) .latest)
public def case16n4q31 : SourceP := .link 27 [12,17,14] false
public def case16n4q35 : SourceP := .rule (.outside (.old 522240) (.old 153228) .latest)
public def case16n4q40 : SourceP := .link 28 [13,12,17,16] false
public def case16n4q44 : SourceP := .rule (.outside (.old 522240) (.old 210218) .latest)
public def case16n4q57 : SourceP := .rule (.three (.old 493504) (.old 288560) .latest)
public def case16n4q58 : SourceP := .rule (.triangle (.old 493504) (.old 288560) .latest)
public def case16n4q62 : SourceP := .link 30 [9,17,7] true
public def case16n4q64 : SourceP := .rule (.triangle (.old 493504) (.old 153228) .latest)
public def case16n4q67 : SourceP := .link 31 [17,16] false
public def case16n4q68 : SourceP := .link 31 [17,16] true
public def case16n4q71 : SourceP := .rule (.triangle (.old 210218) .latest (.old 493504))
public def case16n4q72 : SourceP := .rule (.triangle (.old 493504) .latest (.old 210218))
public def case16n4q74 : SourceP := .link 32 [15,7,16] true
public def case16n4q76 : SourceP := .rule (.triangle (.old 493504) (.old 115113) .latest)
public def case16n4q82 : SourceP := .link 33 [9,14] false
public def case16n4q83 : SourceP := .link 33 [9,14] true
public def case16n4q87 : SourceP := .rule (.outside (.old 153228) .latest (.old 288560))
public def case16n4q88 : SourceP := .rule (.triangle (.old 288560) .latest (.old 153228))
public def case16n4q91 : SourceP := .link 34 [13,5] true
public def case16n4q92 : SourceP := .rule (.three (.old 288560) (.old 210218) .latest)
public def case16n4q93 : SourceP := .rule (.triangle (.old 288560) (.old 210218) .latest)
public def case16n4q96 : SourceP := .link 35 [14,5] false
public def case16n4q97 : SourceP := .link 35 [14,5] true
public def case16n4q99 : SourceP := .rule (.triangle (.old 288560) (.old 115113) .latest)
public def case16n4q100 : SourceP := .rule (.outside (.old 288560) (.old 115113) .latest)
public def case16n4q106 : SourceP := .link 36 [12,17,3] true
public def case16n4q107 : SourceP := .rule (.three (.old 153228) (.old 210218) .latest)
public def case16n4q108 : SourceP := .rule (.triangle (.old 153228) (.old 210218) .latest)
public def case16n4q112 : SourceP := .link 37 [7,14,3] true
public def case16n4q120 : SourceP := .link 38 [16,5,3] false
public def case16n4q121 : SourceP := .link 38 [16,5,3] true
public def case16n4q124 : SourceP := .rule (.outside (.old 210218) (.old 115113) .latest)
public def case16n4q129 : SourceP := .rule (.four (.old 522240) (.old 493504) (.old 288560) .latest)
public def case16n4q144 : SourceP := .rule (.four (.old 493504) (.old 288560) (.old 210218) .latest)
public def case16n4q145 : SourceP := .rule (.four (.old 493504) (.old 288560) (.old 115113) .latest)
public def case16n4q146 : SourceP := .rule (.four (.old 493504) (.old 153228) (.old 210218) .latest)
public def case16n4q147 : SourceP := .rule (.four (.old 493504) (.old 153228) (.old 115113) .latest)
public def case16n4q149 : SourceP := .rule (.four (.old 288560) (.old 153228) (.old 210218) .latest)
public def case16n4q151 : SourceP := .rule (.four (.old 288560) (.old 210218) (.old 115113) .latest)
public def case16n4q152 : SourceP := .rule (.four (.old 153228) (.old 210218) (.old 115113) .latest)
public def case16n4q156 : SourceP := .rule (.transfer (.old 522240) (.old 493504) (.old 288560) (.old 153228) .latest .high)
public def case16n4q183 : SourceP := .rule (.incidenceEq (.old 522240) (.old 493504) (.old 210218) .latest (.old 288560) 2)
public def case16n4q186 : SourceP := .rule (.incidenceEq (.old 522240) (.old 493504) (.old 210218) .latest (.old 153228) 1)
public def case16n4q187 : SourceP := .rule (.incidenceEq (.old 522240) (.old 493504) (.old 210218) .latest (.old 153228) 3)
public def case16n4q188 : SourceP := .rule (.incidenceEq (.old 522240) (.old 493504) (.old 210218) .latest (.old 153228) 2)
public def case16n4q204 : SourceP := .rule (.transfer (.old 522240) (.old 288560) (.old 493504) (.old 210218) .latest .high)
public def case16n4q289 : SourceP := .rule (.incidence (.old 522240) (.old 210218) (.old 493504) .latest)
public def case16n4q433 : SourceP := .rule (.fixed (.old 493504) (.old 288560) (.old 522240) .latest (.excludeSize ⟨9,2⟩))
public def case16n4q434 : SourceP := .rule (.sumLower (.old 493504) (.old 288560) (.old 522240) .latest)
public def case16n4q438 : SourceP := .rule (.fixed (.old 493504) (.old 288560) (.old 115113) .latest (.excludeSize ⟨9,2⟩))
public def case16n4q561 : SourceP := .rule (.incidenceEq (.old 493504) (.old 115113) (.old 210218) .latest (.old 288560) 5)
public def case16n4q658 : SourceP := .rule (.fixed (.old 288560) (.old 210218) (.old 522240) .latest .high)
public def case16n4q661 : SourceP := .rule (.sumUpper (.old 288560) (.old 210218) (.old 522240) .latest)
public def case16n4q818 : SourceP := .rule (.transfer (.old 153228) (.old 115113) (.old 493504) (.old 210218) .latest .high)

public def case16n4load : List Ray := [⟨14,3⟩,⟨14,3⟩,⟨14,3⟩,⟨1,0⟩,⟨14,3⟩,⟨1,0⟩,⟨14,3⟩,⟨1,0⟩,⟨1,0⟩,⟨1,0⟩,⟨3,1⟩,⟨14,3⟩,⟨1,0⟩,⟨1,0⟩,⟨4,1⟩,⟨1,0⟩,⟨3,1⟩,⟨1,0⟩,⟨1,0⟩]
public def case16n4labels : List ℕ := [115113,210218,153228,288560,493504,522240]
public def case16n4data : StepP :=
  ⟨[⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨3,1⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩],⟨0x210000000000000018000000000000001002800000000000040880000000000021008000000000000402000000000000020200000000000004200000000000001808000000000000300000000000000020280000000000001c0000000000000033000000000000002500000000000000060000000000000038000000000000001c0a9000000000003302a000000000002528c000000000000623000000000000382c0000000000003f8000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001,41,207,0x28000000000000000a000000000000000000270b000000000018000000000000000000000025001f260c0000000000000000000000221a0000000000000000000000000000000000000000210700000010000000000d00000000000000000000002000001314000000000900000000000000001500000000000012000000000000170000000000000000000006230f001e16000000000000000000080000000000000011000000000000001c050e00001b00000000000000190000000400000000001d00030000240200010000⟩,⟨⟨0x6060606060600000000000000000000000000000000000000,0x1010101010100000000000000000000000000000000000000⟩,⟨0x20405060305020505040308060605050a0a0a0a0a0a000103010401010e000100010e010e010e0e0e,0x1010100010001010100020101010102020202020200000100010000030000000003000300030303⟩⟩,
  .showLower 9 ⟨1,0⟩ case16n4q57 (
  .showUpper 20 ⟨6,1⟩ case16n4q58 (
  .showUpper 21 ⟨6,1⟩ case16n4q58 (
  .showLower 31 ⟨3,1⟩ case16n4q71 (
  .showUpper 23 ⟨7,1⟩ case16n4q72 (
  .showLower 34 ⟨1,0⟩ case16n4q92 (
  .showLower 36 ⟨1,0⟩ case16n4q107 (
  .showLower 16 ⟨2,1⟩ case16n4q68 (
  .split 14 ⟨3,1⟩ (
  .showUpper 26 ⟨4,1⟩ case16n4q23 (
  .showUpper 33 ⟨4,1⟩ case16n4q83 (
  .showUpper 35 ⟨4,1⟩ case16n4q97 (
  .showUpper 19 ⟨9,2⟩ case16n4q25 (
  .showUpper 22 ⟨7,1⟩ case16n4q88 (
  .showUpper 24 ⟨9,2⟩ case16n4q99 (
  .showUpper 28 ⟨5,1⟩ case16n4q44 (
  .showUpper 19 ⟨8,2⟩ case16n4q433 (
  .showUpper 24 ⟨8,2⟩ case16n4q438 (
  .showUpper 25 ⟨4,1⟩ case16n4q17 (
  .split 14 ⟨2,1⟩ (
  .showUpper 26 ⟨3,1⟩ case16n4q23 (
  .showUpper 33 ⟨3,1⟩ case16n4q83 (
  .showUpper 19 ⟨7,2⟩ case16n4q129 (
  .showLower 36 ⟨2,0⟩ case16n4q149 (
  .showUpper 25 ⟨3,1⟩ case16n4q156 (
  .showUpper 19 ⟨6,2⟩ case16n4q129 (
  .showUpper 31 ⟨3,1⟩ case16n4q289 (
  .showUpper 23 ⟨6,1⟩ case16n4q72 (
  .showLower 28 ⟨4,1⟩ case16n4q188 (
  .clash case16n4q44)))))))))) (
  .showLower 26 ⟨3,1⟩ case16n4q22 (
  .split 16 ⟨2,1⟩ (
  .showLower 17 ⟨1,0⟩ case16n4q68 (
  .showUpper 31 ⟨3,1⟩ case16n4q68 (
  .showUpper 23 ⟨6,1⟩ case16n4q72 (
  .showLower 34 ⟨2,0⟩ case16n4q144 (
  .showUpper 37 ⟨4,1⟩ case16n4q818 (
  .showUpper 28 ⟨4,1⟩ case16n4q44 (
  .showLower 13 ⟨1,0⟩ case16n4q91 (
  .showLower 5 ⟨1,0⟩ case16n4q91 (
  .showUpper 12 ⟨0,0⟩ case16n4q40 (
  .showLower 26 ⟨4,1⟩ case16n4q22 (
  .showLower 35 ⟨4,1⟩ case16n4q96 (
  .showLower 19 ⟨8,2⟩ case16n4q204 (
  .showLower 25 ⟨4,1⟩ case16n4q434 (
  .showLower 24 ⟨7,2⟩ case16n4q100 (
  .showLower 15 ⟨1,0⟩ case16n4q14 (
  .split 7 ⟨0,0⟩ (
  .showUpper 32 ⟨3,1⟩ case16n4q74 (
  .showUpper 24 ⟨7,2⟩ case16n4q145 (
  .showUpper 3 ⟨0,0⟩ case16n4q11 (
  .showUpper 36 ⟨1,0⟩ case16n4q106 (
  .showUpper 37 ⟨3,1⟩ case16n4q112 (
  .showUpper 38 ⟨3,1⟩ case16n4q121 (
  .clash case16n4q152))))))) (
  .showUpper 3 ⟨0,0⟩ case16n4q11 (
  .showLower 24 ⟨8,2⟩ case16n4q11 (
  .showUpper 36 ⟨1,0⟩ case16n4q106 (
  .showUpper 38 ⟨3,1⟩ case16n4q121 (
  .clash case16n4q152))))))))))))))))))))) (
  .showLower 38 ⟨3,1⟩ case16n4q120 (
  .split 17 ⟨0,0⟩ (
  .showUpper 31 ⟨3,1⟩ case16n4q68 (
  .showUpper 23 ⟨6,1⟩ case16n4q72 (
  .showLower 34 ⟨2,0⟩ case16n4q144 (
  .showUpper 28 ⟨4,1⟩ case16n4q44 (
  .showUpper 38 ⟨4,1⟩ case16n4q124 (
  .showLower 13 ⟨1,0⟩ case16n4q91 (
  .showLower 5 ⟨1,0⟩ case16n4q91 (
  .showUpper 12 ⟨0,0⟩ case16n4q40 (
  .showUpper 3 ⟨0,0⟩ case16n4q120 (
  .clash case16n4q106)))))))))) (
  .showUpper 15 ⟨0,0⟩ case16n4q13 (
  .showLower 31 ⟨4,1⟩ case16n4q67 (
  .split 7 ⟨0,0⟩ (
  .showUpper 30 ⟨2,0⟩ case16n4q62 (
  .showUpper 32 ⟨3,1⟩ case16n4q74 (
  .showUpper 24 ⟨7,2⟩ case16n4q145 (
  .split 3 ⟨0,0⟩ (
  .showUpper 37 ⟨3,1⟩ case16n4q112 (
  .split 5 ⟨0,0⟩ (
  .showLower 13 ⟨1,0⟩ case16n4q91 (
  .showUpper 38 ⟨3,1⟩ case16n4q121 (
  .showUpper 23 ⟨6,1⟩ case16n4q561 (
  .showLower 28 ⟨5,1⟩ case16n4q40 (
  .clash case16n4q44))))) (
  .showLower 24 ⟨7,2⟩ case16n4q11 (
  .showUpper 22 ⟨6,1⟩ case16n4q147 (
  .showUpper 27 ⟨4,1⟩ case16n4q35 (
  .showUpper 12 ⟨0,0⟩ case16n4q31 (
  .showUpper 36 ⟨1,0⟩ case16n4q106 (
  .showUpper 23 ⟨6,1⟩ case16n4q108 (
  .showLower 34 ⟨2,0⟩ case16n4q149 (
  .showUpper 28 ⟨4,1⟩ case16n4q44 (
  .clash case16n4q183))))))))))) (
  .showUpper 5 ⟨0,0⟩ case16n4q11 (
  .showLower 24 ⟨7,2⟩ case16n4q11 (
  .showUpper 35 ⟨3,1⟩ case16n4q97 (
  .clash case16n4q145)))))))) (
  .showLower 24 ⟨7,2⟩ case16n4q11 (
  .split 3 ⟨0,0⟩ (
  .split 5 ⟨0,0⟩ (
  .showLower 13 ⟨1,0⟩ case16n4q91 (
  .showUpper 34 ⟨1,0⟩ case16n4q91 (
  .showUpper 35 ⟨3,1⟩ case16n4q97 (
  .showUpper 38 ⟨3,1⟩ case16n4q121 (
  .showUpper 23 ⟨6,1⟩ case16n4q151 (
  .showLower 28 ⟨5,1⟩ case16n4q40 (
  .clash case16n4q44))))))) (
  .split 13 ⟨0,0⟩ (
  .showUpper 26 ⟨3,1⟩ case16n4q23 (
  .showUpper 34 ⟨1,0⟩ case16n4q91 (
  .showUpper 19 ⟨7,2⟩ case16n4q658 (
  .showUpper 28 ⟨4,1⟩ case16n4q661 (
  .showUpper 23 ⟨6,1⟩ case16n4q93 (
  .showLower 36 ⟨2,0⟩ case16n4q149 (
  .clash case16n4q188))))))) (
  .showUpper 12 ⟨0,0⟩ case16n4q1 (
  .showLower 28 ⟨5,1⟩ case16n4q40 (
  .showUpper 36 ⟨1,0⟩ case16n4q106 (
  .showLower 23 ⟨7,1⟩ case16n4q44 (
  .clash case16n4q187))))))) (
  .showUpper 12 ⟨0,0⟩ case16n4q7 (
  .showLower 22 ⟨7,1⟩ case16n4q7 (
  .showUpper 5 ⟨0,0⟩ case16n4q11 (
  .showUpper 36 ⟨2,0⟩ case16n4q106 (
  .showLower 34 ⟨2,0⟩ case16n4q149 (
  .clash case16n4q91)))))))))))))))))))))))))) (
  .showLower 33 ⟨5,1⟩ case16n4q82 (
  .showLower 22 ⟨7,1⟩ case16n4q87 (
  .showLower 30 ⟨2,0⟩ case16n4q64 (
  .showLower 36 ⟨2,0⟩ case16n4q108 (
  .split 16 ⟨2,1⟩ (
  .showUpper 25 ⟨4,1⟩ case16n4q14 (
  .showUpper 31 ⟨3,1⟩ case16n4q68 (
  .showUpper 19 ⟨9,2⟩ case16n4q16 (
  .showLower 34 ⟨2,0⟩ case16n4q144 (
  .showUpper 26 ⟨4,1⟩ case16n4q204 (
  .showLower 13 ⟨1,0⟩ case16n4q91 (
  .clash case16n4q22))))))) (
  .showLower 38 ⟨3,1⟩ case16n4q120 (
  .split 17 ⟨0,0⟩ (
  .showLower 7 ⟨1,0⟩ case16n4q62 (
  .showUpper 30 ⟨2,0⟩ case16n4q62 (
  .showUpper 31 ⟨3,1⟩ case16n4q68 (
  .showLower 12 ⟨1,0⟩ case16n4q106 (
  .showLower 3 ⟨1,0⟩ case16n4q106 (
  .showUpper 36 ⟨2,0⟩ case16n4q106 (
  .showUpper 22 ⟨7,1⟩ case16n4q146 (
  .clash case16n4q7)))))))) (
  .showLower 31 ⟨4,1⟩ case16n4q67 (
  .showLower 28 ⟨5,1⟩ case16n4q186 (
  .split 7 ⟨0,0⟩ (
  .showUpper 30 ⟨2,0⟩ case16n4q62 (
  .showUpper 32 ⟨4,1⟩ case16n4q74 (
  .showUpper 37 ⟨5,1⟩ case16n4q112 (
  .showUpper 24 ⟨9,2⟩ case16n4q147 (
  .showUpper 24 ⟨8,2⟩ case16n4q438 (
  .showUpper 35 ⟨4,1⟩ case16n4q100 (
  .showUpper 5 ⟨0,0⟩ case16n4q96 (
  .showLower 13 ⟨1,0⟩ case16n4q91 (
  .showUpper 34 ⟨1,0⟩ case16n4q91 (
  .showLower 19 ⟨9,2⟩ case16n4q1 (
  .showUpper 23 ⟨6,1⟩ case16n4q93 (
  .showUpper 28 ⟨5,1⟩ case16n4q44 (
  .showLower 19 ⟨10,2⟩ case16n4q433 (
  .showLower 25 ⟨5,1⟩ case16n4q434 (
  .showUpper 12 ⟨0,0⟩ case16n4q40 (
  .showLower 15 ⟨1,0⟩ case16n4q14 (
  .showLower 3 ⟨1,0⟩ case16n4q106 (
  .clash case16n4q11)))))))))))))))))) (
  .showUpper 15 ⟨0,0⟩ case16n4q3 (
  .showUpper 32 ⟨4,1⟩ case16n4q74 (
  .showUpper 25 ⟨4,1⟩ case16n4q14 (
  .showUpper 24 ⟨9,2⟩ case16n4q76 (
  .showUpper 24 ⟨8,2⟩ case16n4q438 (
  .showUpper 19 ⟨9,2⟩ case16n4q16 (
  .showUpper 5 ⟨0,0⟩ case16n4q11 (
  .showUpper 3 ⟨0,0⟩ case16n4q11 (
  .showUpper 38 ⟨3,1⟩ case16n4q121 (
  .showUpper 23 ⟨6,1⟩ case16n4q561 (
  .showLower 19 ⟨9,2⟩ case16n4q44 (
  .clash case16n4q433)))))))))))))))))))))))))))))),
  []⟩

public theorem case16n4ok :
    case16n4data.check series5 case16n4load case16n4labels=true := by decide +kernel

public theorem case16n4no (o : series5.Valid ι F) (h : Geometry (series5.t.val ι) F) :
    ¬NodeP F (values ι case16n4load) case16n4labels :=
  StepP.reject o h case16n4ok trivial

public def case16n3q1 : SourceP := .link 18 [10,14,17,13,15,12,11] false
public def case16n3q3 : SourceP := .link 19 [5,14,17,6,15,7] false
public def case16n3q4 : SourceP := .link 19 [5,14,17,6,15,7] true
public def case16n3q5 : SourceP := .link 20 [3,17,13,4,12,7] false
public def case16n3q7 : SourceP := .link 21 [1,6,13,2,11] false
public def case16n3q9 : SourceP := .link 22 [0,15,4,12,7,2,11] false
public def case16n3q12 : SourceP := .link 23 [14,17,15] true
public def case16n3q14 : SourceP := .rule (.triangle (.old 261120) (.old 246752) .latest)
public def case16n3q20 : SourceP := .link 24 [17,13,12] false
public def case16n3q21 : SourceP := .link 24 [17,13,12] true
public def case16n3q24 : SourceP := .rule (.outside (.old 261120) (.old 144280) .latest)
public def case16n3q29 : SourceP := .link 25 [13,11] false
public def case16n3q30 : SourceP := .link 25 [13,11] true
public def case16n3q32 : SourceP := .rule (.triangle (.old 261120) (.old 76614) .latest)
public def case16n3q33 : SourceP := .rule (.outside (.old 261120) (.old 76614) .latest)
public def case16n3q39 : SourceP := .link 26 [15,12,11] true
public def case16n3q41 : SourceP := .rule (.triangle (.old 261120) (.old 105109) .latest)
public def case16n3q48 : SourceP := .link 27 [17,7] true
public def case16n3q49 : SourceP := .rule (.three (.old 246752) (.old 144280) .latest)
public def case16n3q50 : SourceP := .rule (.triangle (.old 246752) (.old 144280) .latest)
public def case16n3q53 : SourceP := .rule (.three (.old 246752) (.old 76614) .latest)
public def case16n3q54 : SourceP := .rule (.triangle (.old 246752) (.old 76614) .latest)
public def case16n3q58 : SourceP := .link 28 [15,7] true
public def case16n3q61 : SourceP := .rule (.triangle (.old 105109) .latest (.old 246752))
public def case16n3q65 : SourceP := .rule (.triangle (.old 76614) .latest (.old 144280))
public def case16n3q68 : SourceP := .link 29 [4,12,7] true
public def case16n3q74 : SourceP := .link 30 [2,11] true
public def case16n3q75 : SourceP := .rule (.three (.old 76614) (.old 105109) .latest)
public def case16n3q79 : SourceP := .rule (.four (.old 261120) (.old 246752) (.old 144280) .latest)
public def case16n3q80 : SourceP := .rule (.four (.old 261120) (.old 246752) (.old 76614) .latest)
public def case16n3q85 : SourceP := .rule (.four (.old 246752) (.old 144280) (.old 76614) .latest)
public def case16n3q87 : SourceP := .rule (.four (.old 246752) (.old 76614) (.old 105109) .latest)
public def case16n3q88 : SourceP := .rule (.four (.old 144280) (.old 76614) (.old 105109) .latest)
public def case16n3q128 : SourceP := .rule (.transfer (.old 261120) (.old 144280) (.old 246752) (.old 105109) .latest .high)
public def case16n3q151 : SourceP := .rule (.incidenceEq (.old 261120) (.old 144280) (.old 76614) .latest (.old 105109) 1)
public def case16n3q153 : SourceP := .rule (.incidenceEq (.old 261120) (.old 144280) (.old 76614) .latest (.old 105109) 2)
public def case16n3q172 : SourceP := .rule (.incidenceEq (.old 261120) (.old 76614) (.old 144280) .latest (.old 246752) 2)
public def case16n3q249 : SourceP := .rule (.fixed (.old 246752) (.old 144280) (.old 261120) .latest (.excludeSize ⟨9,2⟩))
public def case16n3q265 : SourceP := .rule (.fixed (.old 246752) (.old 76614) (.old 261120) .latest .high)
public def case16n3q266 : SourceP := .rule (.fixed (.old 246752) (.old 76614) (.old 261120) .latest (.excludeSize ⟨9,2⟩))
public def case16n3q268 : SourceP := .rule (.sumUpper (.old 246752) (.old 76614) (.old 261120) .latest)
public def case16n3q348 : SourceP := .rule (.incidenceEq (.old 144280) .latest (.old 261120) (.old 76614) (.old 105109) 2)

public def case16n3load : List Ray := [⟨14,3⟩,⟨14,3⟩,⟨1,0⟩,⟨14,3⟩,⟨1,0⟩,⟨14,3⟩,⟨1,0⟩,⟨1,0⟩,⟨1,0⟩,⟨3,1⟩,⟨14,3⟩,⟨1,0⟩,⟨1,0⟩,⟨4,1⟩,⟨1,0⟩,⟨3,1⟩,⟨1,0⟩,⟨1,0⟩]
public def case16n3labels : List ℕ := [105109,76614,144280,246752,261120]
public def case16n3data : StepP :=
  ⟨[⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨3,1⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩],⟨0x804000000000000109000000000000080800000000000020080000000000000980000000000000028000000000000023000000000000002c000000000000000989500000000000028460000000000023098000000000002c0e0000000000002fc00000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001,31,107,0x1100000000000000001200000000000000180000090000000000000000190000001a0000001d00000600000a0d0000000000000010000000001c130000000800000015001700000005000c0000000f1400000007001e1b00040b000e00000000030016000200010000⟩,⟨⟨0x606060606000000000000000000000000000000000000,0x101010101000000000000000000000000000000000000⟩,⟨0x2030402050506050a0a0a0a0a010003010401010e000001010e010e010e0e,0x100010101010202020202000001000100000300000000030003000303⟩⟩,
  .showLower 27 ⟨1,0⟩ case16n3q49 (
  .showUpper 20 ⟨7,1⟩ case16n3q50 (
  .showLower 6 ⟨1,0⟩ case16n3q53 (
  .showUpper 19 ⟨6,1⟩ case16n3q54 (
  .showUpper 21 ⟨6,1⟩ case16n3q54 (
  .showLower 28 ⟨3,1⟩ case16n3q61 (
  .showLower 13 ⟨3,1⟩ case16n3q65 (
  .showLower 30 ⟨1,0⟩ case16n3q75 (
  .showLower 15 ⟨2,1⟩ case16n3q58 (
  .split 13 ⟨3,1⟩ (
  .showUpper 25 ⟨4,1⟩ case16n3q30 (
  .showUpper 20 ⟨6,1⟩ case16n3q65 (
  .showLower 27 ⟨2,0⟩ case16n3q85 (
  .showLower 29 ⟨2,0⟩ case16n3q88 (
  .showLower 24 ⟨4,1⟩ case16n3q172 (
  .showUpper 18 ⟨9,2⟩ case16n3q32 (
  .showLower 17 ⟨1,0⟩ case16n3q48 (
  .showLower 7 ⟨1,0⟩ case16n3q48 (
  .showUpper 18 ⟨8,2⟩ case16n3q266 (
  .showUpper 24 ⟨4,1⟩ case16n3q24 (
  .showUpper 12 ⟨0,0⟩ case16n3q20 (
  .showLower 4 ⟨1,0⟩ case16n3q68 (
  .showUpper 29 ⟨2,0⟩ case16n3q68 (
  .showUpper 3 ⟨0,0⟩ case16n3q5 (
  .showUpper 22 ⟨6,1⟩ case16n3q88 (
  .showLower 30 ⟨2,0⟩ case16n3q88 (
  .showLower 2 ⟨1,0⟩ case16n3q74 (
  .showLower 11 ⟨1,0⟩ case16n3q74 (
  .showUpper 1 ⟨0,0⟩ case16n3q7 (
  .showUpper 0 ⟨0,0⟩ case16n3q9 (
  .showUpper 15 ⟨2,1⟩ case16n3q9 (
  .showUpper 28 ⟨3,1⟩ case16n3q58 (
  .showLower 18 ⟨8,2⟩ case16n3q128 (
  .showLower 23 ⟨4,1⟩ case16n3q80 (
  .showLower 14 ⟨1,0⟩ case16n3q12 (
  .showUpper 10 ⟨0,0⟩ case16n3q1 (
  .showUpper 5 ⟨0,0⟩ case16n3q3 (
  .matchRow [⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨1,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨3,1⟩,⟨1,0⟩,⟨2,1⟩,⟨0,0⟩,⟨1,0⟩])))))))))))))))))))))))))))) (
  .split 17 ⟨0,0⟩ (
  .showUpper 23 ⟨4,1⟩ case16n3q12 (
  .showUpper 24 ⟨5,1⟩ case16n3q21 (
  .showLower 7 ⟨1,0⟩ case16n3q48 (
  .showUpper 27 ⟨1,0⟩ case16n3q48 (
  .showUpper 18 ⟨9,2⟩ case16n3q79 (
  .showUpper 18 ⟨8,2⟩ case16n3q249 (
  .showUpper 20 ⟨6,1⟩ case16n3q50 (
  .showUpper 25 ⟨4,1⟩ case16n3q33 (
  .showUpper 24 ⟨4,1⟩ case16n3q24 (
  .showLower 29 ⟨2,0⟩ case16n3q348 (
  .showUpper 11 ⟨0,0⟩ case16n3q29 (
  .showUpper 22 ⟨6,1⟩ case16n3q151 (
  .showUpper 30 ⟨1,0⟩ case16n3q153 (
  .showUpper 12 ⟨0,0⟩ case16n3q20 (
  .showLower 4 ⟨1,0⟩ case16n3q68 (
  .showLower 2 ⟨1,0⟩ case16n3q74 (
  .showLower 28 ⟨4,1⟩ case16n3q87 (
  .showUpper 3 ⟨0,0⟩ case16n3q5 (
  .showUpper 1 ⟨0,0⟩ case16n3q7 (
  .showLower 15 ⟨3,1⟩ case16n3q58 (
  .showUpper 5 ⟨1,0⟩ case16n3q3 (
  .showUpper 0 ⟨0,0⟩ case16n3q9 (
  .split 14 ⟨0,0⟩ (
  .showLower 5 ⟨1,0⟩ case16n3q4 (
  .showUpper 23 ⟨3,1⟩ case16n3q12 (
  .showUpper 18 ⟨7,2⟩ case16n3q79 (
  .showUpper 10 ⟨0,0⟩ case16n3q1 (
  .matchRow [⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨1,0⟩,⟨1,0⟩,⟨1,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨4,1⟩,⟨0,0⟩,⟨3,1⟩,⟨0,0⟩,⟨0,0⟩]))))) (
  .showUpper 10 ⟨0,0⟩ case16n3q1 (
  .showUpper 5 ⟨0,0⟩ case16n3q3 (
  .matchRow [⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨1,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨4,1⟩,⟨1,0⟩,⟨3,1⟩,⟨0,0⟩,⟨0,0⟩])))))))))))))))))))))))))) (
  .showLower 24 ⟨5,1⟩ case16n3q20 (
  .showLower 18 ⟨8,2⟩ case16n3q24 (
  .showLower 23 ⟨4,1⟩ case16n3q265 (
  .split 12 ⟨0,0⟩ (
  .showUpper 26 ⟨4,1⟩ case16n3q39 (
  .showUpper 29 ⟨2,0⟩ case16n3q68 (
  .showUpper 18 ⟨9,2⟩ case16n3q41 (
  .showUpper 18 ⟨8,2⟩ case16n3q266 (
  .showUpper 25 ⟨4,1⟩ case16n3q268 (
  .showLower 20 ⟨7,1⟩ case16n3q24 (
  .showUpper 30 ⟨1,0⟩ case16n3q153 (
  .clash case16n3q88)))))))) (
  .showLower 24 ⟨6,1⟩ case16n3q20 (
  .showLower 18 ⟨10,2⟩ case16n3q24 (
  .showLower 28 ⟨4,1⟩ case16n3q128 (
  .showLower 23 ⟨5,1⟩ case16n3q14 (
  .showLower 25 ⟨5,1⟩ case16n3q32 (
  .showLower 15 ⟨3,1⟩ case16n3q58 (
  .showLower 14 ⟨1,0⟩ case16n3q12 (
  .showLower 11 ⟨1,0⟩ case16n3q30 (
  .clash case16n3q1))))))))))))))))))))))),
  [[⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨1,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨4,1⟩,⟨1,0⟩,⟨3,1⟩,⟨0,0⟩,⟨0,0⟩],[⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨1,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨3,1⟩,⟨1,0⟩,⟨2,1⟩,⟨0,0⟩,⟨1,0⟩],[⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨1,0⟩,⟨1,0⟩,⟨1,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨4,1⟩,⟨0,0⟩,⟨3,1⟩,⟨0,0⟩,⟨0,0⟩]]⟩

public theorem case16n3ok :
    case16n3data.check series5 case16n3load case16n3labels=true := by decide +kernel

public theorem case16n3no (o : series5.Valid ι F) (h : Geometry (series5.t.val ι) F) :
    ¬NodeP F (values ι case16n3load) case16n3labels :=
  StepP.reject o h case16n3ok ⟨(ContinuesP.of_child (by decide +kernel) (case16n4no o h)),⟨(ContinuesP.of_child (by decide +kernel) (case16n5no o h)),⟨(ContinuesP.of_child (by decide +kernel) (case16n6no o h)),trivial⟩⟩⟩

public def case16n2q7 : SourceP := .link 20 [1,6,12,2,10] false
public def case16n2q53 : SourceP := .rule (.three (.old 123360) (.old 38214) .latest)
public def case16n2q54 : SourceP := .rule (.triangle (.old 123360) (.old 38214) .latest)
public def case16n2q72 : SourceP := .link 28 [2,10] true
public def case16n2q75 : SourceP := .rule (.triangle (.old 52501) .latest (.old 38214))
public def case16n2q86 : SourceP := .rule (.four (.old 72088) (.old 38214) (.old 52501) .latest)
public def case16n2q278 : SourceP := .rule (.incidenceEq (.old 123360) (.old 38214) (.old 72088) (.old 52501) .latest 2)

public def case16n2load : List Ray := [⟨14,3⟩,⟨14,3⟩,⟨1,0⟩,⟨14,3⟩,⟨1,0⟩,⟨14,3⟩,⟨1,0⟩,⟨1,0⟩,⟨4,1⟩,⟨14,3⟩,⟨1,0⟩,⟨1,0⟩,⟨4,1⟩,⟨1,0⟩,⟨3,1⟩,⟨1,0⟩,⟨1,0⟩]
public def case16n2labels : List ℕ := [52501,38214,72088,123360,130560]
public def case16n2data : StepP :=
  ⟨[⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨4,1⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩],⟨0x404000000000000081000000000000100800000000000004c000000000000001400000000000001180000000000000160000000000000004c150000000000001446000000000001189800000000000160e00000000000017e0000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001,29,107,0x110000001700000000001800190000000009000000000000000000001a000000000000001c0600000a0d000000000014001000000000000000000008000000000000130000051b0c0012000f000000000700001600040b000e00000000030000000215010000⟩,⟨⟨0x6060606060000000000000000000000000000000000,0x1010101010000000000000000000000000000000000⟩,⟨0x20202050506050a0a0a0a0a010003010401010e0001010e010e010e0e,0x101010102020202020000010001000003000000030003000303⟩⟩,
  .showLower 6 ⟨1,0⟩ case16n2q53 (
  .showUpper 20 ⟨6,1⟩ case16n2q54 (
  .showLower 28 ⟨2,0⟩ case16n2q75 (
  .showUpper 27 ⟨1,0⟩ case16n2q278 (
  .showLower 2 ⟨1,0⟩ case16n2q72 (
  .showLower 10 ⟨1,0⟩ case16n2q72 (
  .showLower 12 ⟨4,1⟩ case16n2q86 (
  .clash case16n2q7))))))),
  []⟩

public theorem case16n2ok :
    case16n2data.check series5 case16n2load case16n2labels=true := by decide +kernel

public theorem case16n2no (o : series5.Valid ι F) (h : Geometry (series5.t.val ι) F) :
    ¬NodeP F (values ι case16n2load) case16n2labels :=
  StepP.reject o h case16n2ok trivial

public def case16n1q1 : SourceP := .link 13 [6,10,8,7,11] false
public def case16n1q2 : SourceP := .link 13 [6,10,8,7,11] true
public def case16n1q3 : SourceP := .link 14 [2,10,4,3,11,5] false
public def case16n1q5 : SourceP := .link 15 [1,8,4,5] false
public def case16n1q6 : SourceP := .link 15 [1,8,4,5] true
public def case16n1q7 : SourceP := .link 16 [0,7,3,11,5] false
public def case16n1q8 : SourceP := .link 16 [0,7,3,11,5] true
public def case16n1q9 : SourceP := .link 17 [10,11] false
public def case16n1q10 : SourceP := .link 17 [10,11] true
public def case16n1q12 : SourceP := .rule (.triangle (.old 8128) (.old 7228) .latest)
public def case16n1q18 : SourceP := .rule (.three (.old 8128) (.old 4914) .latest)
public def case16n1q19 : SourceP := .rule (.triangle (.old 8128) (.old 4914) .latest)
public def case16n1q23 : SourceP := .link 18 [7,11] true
public def case16n1q24 : SourceP := .rule (.three (.old 8128) (.old 2729) .latest)
public def case16n1q25 : SourceP := .rule (.triangle (.old 8128) (.old 2729) .latest)
public def case16n1q28 : SourceP := .link 19 [4,5] false
public def case16n1q29 : SourceP := .link 19 [4,5] true
public def case16n1q31 : SourceP := .rule (.triangle (.old 7228) (.old 4914) .latest)
public def case16n1q32 : SourceP := .rule (.outside (.old 7228) (.old 4914) .latest)
public def case16n1q37 : SourceP := .link 20 [3,11,5] false
public def case16n1q38 : SourceP := .link 20 [3,11,5] true
public def case16n1q41 : SourceP := .rule (.outside (.old 7228) (.old 2729) .latest)
public def case16n1q48 : SourceP := .rule (.triangle (.old 2729) .latest (.old 4914))
public def case16n1q49 : SourceP := .rule (.triangle (.old 4914) .latest (.old 2729))
public def case16n1q50 : SourceP := .rule (.four (.old 8128) (.old 7228) (.old 4914) .latest)
public def case16n1q51 : SourceP := .rule (.four (.old 8128) (.old 7228) (.old 2729) .latest)
public def case16n1q52 : SourceP := .rule (.four (.old 8128) (.old 4914) (.old 2729) .latest)
public def case16n1q56 : SourceP := .rule (.transfer (.old 8128) (.old 7228) (.old 4914) (.old 2729) .latest .high)
public def case16n1q79 : SourceP := .rule (.fixed (.old 8128) (.old 4914) (.old 7228) .latest .high)
public def case16n1q80 : SourceP := .rule (.fixed (.old 8128) (.old 4914) (.old 7228) .latest (.excludeSize ⟨9,2⟩))
public def case16n1q81 : SourceP := .rule (.sumLower (.old 8128) (.old 4914) (.old 7228) .latest)
public def case16n1q92 : SourceP := .rule (.fixed (.old 8128) (.old 2729) (.old 7228) .latest (.excludeSize ⟨9,2⟩))
public def case16n1q120 : SourceP := .rule (.incidenceEq (.old 7228) (.old 4914) (.old 2729) .latest (.old 8128) 2)

public def case16n1load : List Ray := [⟨15,3⟩,⟨15,3⟩,⟨14,3⟩,⟨1,0⟩,⟨1,0⟩,⟨4,1⟩,⟨14,3⟩,⟨1,0⟩,⟨1,0⟩,⟨4,1⟩,⟨4,1⟩,⟨1,0⟩,⟨1,0⟩]
public def case16n1labels : List ℕ := [2729,4914,7228,8128]
public def case16n1data : StepP :=
  ⟨[⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨4,1⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩],⟨0x828000000000000003000000000000008800000000000000c0000000000000008a900000000000001320000000000000c3c0000000000000dc00000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001,21,77,0xf000000000011000000000600001000000000000d00000e07090013000b000000000000000000000000000500000000000008000a000012000000040c000000000014030000000200010000⟩,⟨⟨0x606060600000000000000000000000000,0x101010100000000000000000000000000⟩,⟨0x60502050a0a0a0a0001040001010e0401010e0f0f,0x10100010202020200000100000003010000030303⟩⟩,
  .showLower 8 ⟨1,0⟩ case16n1q18 (
  .showUpper 13 ⟨6,1⟩ case16n1q19 (
  .showUpper 15 ⟨6,1⟩ case16n1q19 (
  .showLower 18 ⟨1,0⟩ case16n1q24 (
  .showUpper 16 ⟨7,1⟩ case16n1q25 (
  .showLower 5 ⟨3,1⟩ case16n1q48 (
  .split 5 ⟨3,1⟩ (
  .showLower 1 ⟨1,0⟩ case16n1q6 (
  .showUpper 19 ⟨4,1⟩ case16n1q29 (
  .showUpper 16 ⟨6,1⟩ case16n1q49 (
  .showLower 18 ⟨2,0⟩ case16n1q52 (
  .showLower 20 ⟨4,1⟩ case16n1q120 (
  .showUpper 14 ⟨9,2⟩ case16n1q31 (
  .showLower 14 ⟨7,2⟩ case16n1q41 (
  .showLower 7 ⟨1,0⟩ case16n1q23 (
  .showLower 11 ⟨1,0⟩ case16n1q23 (
  .showUpper 17 ⟨4,1⟩ case16n1q56 (
  .showLower 17 ⟨3,1⟩ case16n1q79 (
  .showUpper 14 ⟨8,2⟩ case16n1q80 (
  .showUpper 10 ⟨3,1⟩ case16n1q1 (
  .showUpper 0 ⟨1,0⟩ case16n1q7 (
  .showLower 10 ⟨2,1⟩ case16n1q10 (
  .showUpper 20 ⟨4,1⟩ case16n1q41 (
  .showUpper 6 ⟨1,0⟩ case16n1q1 (
  .showUpper 3 ⟨0,0⟩ case16n1q37 (
  .showLower 0 ⟨1,0⟩ case16n1q8 (
  .split 10 ⟨2,1⟩ (
  .showLower 6 ⟨1,0⟩ case16n1q2 (
  .showUpper 17 ⟨3,1⟩ case16n1q10 (
  .showUpper 14 ⟨7,2⟩ case16n1q50 (
  .showLower 19 ⟨4,1⟩ case16n1q50 (
  .showLower 4 ⟨1,0⟩ case16n1q29 (
  .showUpper 2 ⟨0,0⟩ case16n1q3 (
  .showUpper 1 ⟨1,0⟩ case16n1q5 (
  .matchRow [⟨1,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨3,1⟩,⟨1,0⟩,⟨1,0⟩,⟨1,0⟩,⟨0,0⟩,⟨2,1⟩,⟨1,0⟩,⟨0,0⟩])))))))) (
  .showUpper 6 ⟨0,0⟩ case16n1q1 (
  .showLower 17 ⟨4,1⟩ case16n1q9 (
  .showLower 14 ⟨8,2⟩ case16n1q56 (
  .showLower 19 ⟨4,1⟩ case16n1q81 (
  .showLower 4 ⟨1,0⟩ case16n1q29 (
  .showUpper 2 ⟨0,0⟩ case16n1q3 (
  .showUpper 1 ⟨1,0⟩ case16n1q5 (
  .matchRow [⟨1,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨3,1⟩,⟨0,0⟩,⟨1,0⟩,⟨1,0⟩,⟨0,0⟩,⟨3,1⟩,⟨1,0⟩,⟨0,0⟩])))))))))))))))))))))))))))) (
  .showUpper 1 ⟨1,0⟩ case16n1q5 (
  .showLower 19 ⟨4,1⟩ case16n1q28 (
  .showLower 14 ⟨7,2⟩ case16n1q32 (
  .showLower 17 ⟨3,1⟩ case16n1q79 (
  .split 11 ⟨0,0⟩ (
  .showLower 10 ⟨3,1⟩ case16n1q10 (
  .showUpper 17 ⟨4,1⟩ case16n1q10 (
  .showLower 7 ⟨1,0⟩ case16n1q23 (
  .showUpper 18 ⟨1,0⟩ case16n1q23 (
  .showUpper 20 ⟨5,1⟩ case16n1q38 (
  .showUpper 14 ⟨9,2⟩ case16n1q51 (
  .showUpper 14 ⟨8,2⟩ case16n1q92 (
  .showUpper 6 ⟨1,0⟩ case16n1q1 (
  .showUpper 16 ⟨6,1⟩ case16n1q25 (
  .showUpper 20 ⟨4,1⟩ case16n1q41 (
  .showUpper 19 ⟨4,1⟩ case16n1q32 (
  .showUpper 0 ⟨1,0⟩ case16n1q7 (
  .showUpper 3 ⟨0,0⟩ case16n1q37 (
  .showUpper 4 ⟨0,0⟩ case16n1q28 (
  .showLower 0 ⟨1,0⟩ case16n1q8 (
  .showLower 1 ⟨1,0⟩ case16n1q6 (
  .split 10 ⟨3,1⟩ (
  .showLower 6 ⟨1,0⟩ case16n1q2 (
  .showUpper 17 ⟨3,1⟩ case16n1q10 (
  .showUpper 14 ⟨7,2⟩ case16n1q50 (
  .showUpper 2 ⟨0,0⟩ case16n1q3 (
  .matchRow [⟨1,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨4,1⟩,⟨1,0⟩,⟨1,0⟩,⟨1,0⟩,⟨0,0⟩,⟨3,1⟩,⟨0,0⟩,⟨0,0⟩]))))) (
  .showUpper 6 ⟨0,0⟩ case16n1q1 (
  .showUpper 2 ⟨0,0⟩ case16n1q3 (
  .matchRow [⟨1,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨4,1⟩,⟨0,0⟩,⟨1,0⟩,⟨1,0⟩,⟨0,0⟩,⟨4,1⟩,⟨0,0⟩,⟨0,0⟩])))))))))))))))))))) (
  .showLower 20 ⟨5,1⟩ case16n1q37 (
  .showLower 14 ⟨8,2⟩ case16n1q41 (
  .showLower 17 ⟨4,1⟩ case16n1q79 (
  .showLower 10 ⟨3,1⟩ case16n1q10 (
  .split 10 ⟨3,1⟩ (
  .showUpper 17 ⟨4,1⟩ case16n1q10 (
  .showUpper 14 ⟨9,2⟩ case16n1q12 (
  .showUpper 20 ⟨5,1⟩ case16n1q41 (
  .showUpper 14 ⟨8,2⟩ case16n1q80 (
  .showUpper 3 ⟨0,0⟩ case16n1q37 (
  .showUpper 2 ⟨0,0⟩ case16n1q3 (
  .showUpper 4 ⟨0,0⟩ case16n1q3 (
  .showLower 16 ⟨7,1⟩ case16n1q41 (
  .showLower 0 ⟨1,0⟩ case16n1q8 (
  .showLower 1 ⟨1,0⟩ case16n1q6 (
  .showLower 18 ⟨2,0⟩ case16n1q25 (
  .showLower 7 ⟨1,0⟩ case16n1q23 (
  .showUpper 6 ⟨0,0⟩ case16n1q1 (
  .showUpper 0 ⟨1,0⟩ case16n1q7 (
  .matchRow [⟨1,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨4,1⟩,⟨0,0⟩,⟨1,0⟩,⟨1,0⟩,⟨0,0⟩,⟨3,1⟩,⟨1,0⟩,⟨0,0⟩]))))))))))))))) (
  .showUpper 6 ⟨0,0⟩ case16n1q1 (
  .showUpper 7 ⟨0,0⟩ case16n1q1 (
  .showLower 14 ⟨9,2⟩ case16n1q3 (
  .showUpper 18 ⟨1,0⟩ case16n1q23 (
  .showLower 14 ⟨10,2⟩ case16n1q80 (
  .showLower 19 ⟨5,1⟩ case16n1q81 (
  .showUpper 16 ⟨6,1⟩ case16n1q25 (
  .showUpper 20 ⟨5,1⟩ case16n1q41 (
  .showLower 4 ⟨1,0⟩ case16n1q29 (
  .showUpper 0 ⟨1,0⟩ case16n1q7 (
  .showUpper 3 ⟨0,0⟩ case16n1q37 (
  .showUpper 2 ⟨0,0⟩ case16n1q3 (
  .showUpper 1 ⟨0,0⟩ case16n1q5 (
  .showLower 0 ⟨1,0⟩ case16n1q8 (
  .matchRow [⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨4,1⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨4,1⟩,⟨1,0⟩,⟨0,0⟩]))))))))))))))))))))))))))))))),
  [[⟨1,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨4,1⟩,⟨0,0⟩,⟨1,0⟩,⟨1,0⟩,⟨0,0⟩,⟨3,1⟩,⟨1,0⟩,⟨0,0⟩],[⟨1,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨3,1⟩,⟨0,0⟩,⟨1,0⟩,⟨1,0⟩,⟨0,0⟩,⟨3,1⟩,⟨1,0⟩,⟨0,0⟩],[⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨4,1⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨4,1⟩,⟨1,0⟩,⟨0,0⟩],[⟨1,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨4,1⟩,⟨0,0⟩,⟨1,0⟩,⟨1,0⟩,⟨0,0⟩,⟨4,1⟩,⟨0,0⟩,⟨0,0⟩],[⟨1,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨3,1⟩,⟨1,0⟩,⟨1,0⟩,⟨1,0⟩,⟨0,0⟩,⟨2,1⟩,⟨1,0⟩,⟨0,0⟩],[⟨1,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨4,1⟩,⟨1,0⟩,⟨1,0⟩,⟨1,0⟩,⟨0,0⟩,⟨3,1⟩,⟨0,0⟩,⟨0,0⟩]]⟩

public theorem case16n1ok :
    case16n1data.check series5 case16n1load case16n1labels=true := by decide +kernel

public theorem case16n1no (o : series5.Valid ι F) (h : Geometry (series5.t.val ι) F) :
    ¬NodeP F (values ι case16n1load) case16n1labels :=
  StepP.reject o h case16n1ok ⟨(ContinuesP.of_child (by decide +kernel) (case16n2no o h)),⟨(ContinuesP.of_child (by decide +kernel) (case16n3no o h)),⟨(ContinuesP.of_child (by decide +kernel) (case16n7no o h)),⟨(ContinuesP.of_child (by decide +kernel) (case16n9no o h)),⟨(ContinuesP.of_child (by decide +kernel) (case16n17no o h)),⟨(ContinuesP.of_child (by decide +kernel) (case16n19no o h)),trivial⟩⟩⟩⟩⟩⟩

#print axioms case16n4ok
#print axioms case16n4no
#print axioms case16n3ok
#print axioms case16n3no
#print axioms case16n2ok
#print axioms case16n2no
#print axioms case16n1ok
#print axioms case16n1no

end Nano.Pivots
