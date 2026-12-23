module

public import PivotSeriesPart1
import all PivotSeriesPart1

namespace Nano.Pivots
open Finset
set_option maxRecDepth 30000
set_option maxHeartbeats 60000000
variable {α : Type} [DecidableEq α] {F : Finset (Finset α)} {ι : ℕ}

public def case16n20q1 : SourceP := .link 21 [12,17,20,19,13,15,14,16,18] false
public def case16n20q3 : SourceP := .link 22 [7,17,20,19,8,10,9,18] false
public def case16n20q5 : SourceP := .link 23 [5,20,15,10,16,6] false
public def case16n20q7 : SourceP := .link 24 [3,19,14,9,16,4] false
public def case16n20q9 : SourceP := .link 25 [1,13,15,14,2,18,6,4] false
public def case16n20q11 : SourceP := .link 26 [0,8,10,9,16,2,18,6,4] false
public def case16n20q13 : SourceP := .link 27 [17,20,19,18] false
public def case16n20q14 : SourceP := .link 27 [17,20,19,18] true
public def case16n20q16 : SourceP := .rule (.triangle (.old 2093056) (.old 1970048) .latest)
public def case16n20q17 : SourceP := .rule (.outside (.old 2093056) (.old 1970048) .latest)
public def case16n20q22 : SourceP := .link 28 [20,15,16] false
public def case16n20q23 : SourceP := .link 28 [20,15,16] true
public def case16n20q26 : SourceP := .rule (.outside (.old 2093056) (.old 1150048) .latest)
public def case16n20q31 : SourceP := .link 29 [19,14,16] false
public def case16n20q32 : SourceP := .link 29 [19,14,16] true
public def case16n20q35 : SourceP := .rule (.outside (.old 2093056) (.old 608792) .latest)
public def case16n20q40 : SourceP := .link 30 [13,15,14,18] false
public def case16n20q41 : SourceP := .link 30 [13,15,14,18] true
public def case16n20q43 : SourceP := .rule (.triangle (.old 2093056) (.old 321622) .latest)
public def case16n20q49 : SourceP := .link 31 [16,18] false
public def case16n20q50 : SourceP := .link 31 [16,18] true
public def case16n20q57 : SourceP := .link 32 [20,10] false
public def case16n20q58 : SourceP := .link 32 [20,10] true
public def case16n20q59 : SourceP := .rule (.three (.old 1970048) (.old 1150048) .latest)
public def case16n20q60 : SourceP := .rule (.triangle (.old 1970048) (.old 1150048) .latest)
public def case16n20q64 : SourceP := .link 33 [19,9] true
public def case16n20q65 : SourceP := .rule (.three (.old 1970048) (.old 608792) .latest)
public def case16n20q66 : SourceP := .rule (.triangle (.old 1970048) (.old 608792) .latest)
public def case16n20q71 : SourceP := .rule (.triangle (.old 321622) .latest (.old 1970048))
public def case16n20q72 : SourceP := .rule (.triangle (.old 1970048) .latest (.old 321622))
public def case16n20q73 : SourceP := .link 34 [8,10,9,18] false
public def case16n20q74 : SourceP := .link 34 [8,10,9,18] true
public def case16n20q77 : SourceP := .rule (.outside (.old 1970048) (.old 329557) .latest)
public def case16n20q84 : SourceP := .rule (.triangle (.old 608792) .latest (.old 1150048))
public def case16n20q85 : SourceP := .rule (.triangle (.old 1150048) .latest (.old 608792))
public def case16n20q87 : SourceP := .link 35 [15,6] true
public def case16n20q88 : SourceP := .rule (.three (.old 1150048) (.old 321622) .latest)
public def case16n20q92 : SourceP := .link 36 [10,16,6] false
public def case16n20q93 : SourceP := .link 36 [10,16,6] true
public def case16n20q101 : SourceP := .link 37 [14,4] false
public def case16n20q102 : SourceP := .link 37 [14,4] true
public def case16n20q103 : SourceP := .rule (.three (.old 608792) (.old 321622) .latest)
public def case16n20q108 : SourceP := .link 38 [9,16,4] true
public def case16n20q116 : SourceP := .link 39 [2,18,6,4] false
public def case16n20q125 : SourceP := .rule (.four (.old 2093056) (.old 1970048) (.old 1150048) .latest)
public def case16n20q126 : SourceP := .rule (.four (.old 2093056) (.old 1970048) (.old 608792) .latest)
public def case16n20q130 : SourceP := .rule (.four (.old 2093056) (.old 1150048) (.old 321622) .latest)
public def case16n20q132 : SourceP := .rule (.four (.old 2093056) (.old 608792) (.old 321622) .latest)
public def case16n20q135 : SourceP := .rule (.four (.old 1970048) (.old 1150048) (.old 608792) .latest)
public def case16n20q136 : SourceP := .rule (.four (.old 1970048) (.old 1150048) (.old 321622) .latest)
public def case16n20q137 : SourceP := .rule (.four (.old 1970048) (.old 1150048) (.old 329557) .latest)
public def case16n20q139 : SourceP := .rule (.four (.old 1970048) (.old 608792) (.old 329557) .latest)
public def case16n20q147 : SourceP := .rule (.transfer (.old 2093056) (.old 1970048) (.old 1150048) (.old 608792) .latest .high)
public def case16n20q201 : SourceP := .rule (.transfer (.old 2093056) (.old 1150048) (.old 1970048) (.old 321622) .latest .high)
public def case16n20q248 : SourceP := .rule (.incidenceEq (.old 2093056) (.old 1150048) (.old 329557) .latest (.old 1970048) 5)
public def case16n20q314 : SourceP := .rule (.transfer (.old 2093056) (.old 321622) (.old 1150048) (.old 608792) .latest .high)
public def case16n20q481 : SourceP := .rule (.one (.old 1970048) (.old 1150048) .latest (.old 321622))
public def case16n20q484 : SourceP := .rule (.fixed (.old 1970048) (.old 1150048) (.old 2093056) .latest (.excludeSize ⟨9,2⟩))
public def case16n20q487 : SourceP := .rule (.transfer (.old 1970048) (.old 1150048) (.old 2093056) .latest (.old 321622) .low)
public def case16n20q491 : SourceP := .rule (.fixed (.old 1970048) (.old 1150048) (.old 329557) .latest (.excludeSize ⟨9,2⟩))
public def case16n20q505 : SourceP := .rule (.incidenceEq (.old 1970048) (.old 1150048) (.old 608792) (.old 321622) .latest 2)
public def case16n20q535 : SourceP := .rule (.one (.old 1970048) (.old 608792) .latest (.old 321622))
public def case16n20q538 : SourceP := .rule (.fixed (.old 1970048) (.old 608792) (.old 2093056) .latest (.excludeSize ⟨9,2⟩))
public def case16n20q541 : SourceP := .rule (.transfer (.old 1970048) (.old 608792) (.old 2093056) .latest (.old 321622) .low)
public def case16n20q542 : SourceP := .rule (.transfer (.old 1970048) (.old 608792) (.old 2093056) .latest (.old 321622) .high)
public def case16n20q548 : SourceP := .rule (.transfer (.old 1970048) (.old 608792) (.old 329557) .latest (.old 321622) .low)
public def case16n20q591 : SourceP := .rule (.transfer (.old 1970048) (.old 329557) (.old 1150048) (.old 608792) .latest .high)
public def case16n20q738 : SourceP := .rule (.fixed (.old 1150048) (.old 321622) (.old 2093056) .latest (.excludeSize ⟨9,2⟩))
public def case16n20q759 : SourceP := .rule (.incidenceEq (.old 1150048) (.old 321622) (.old 1970048) (.old 608792) .latest 2)
public def case16n20q792 : SourceP := .rule (.transfer (.old 1150048) (.old 329557) (.old 1970048) (.old 321622) .latest .high)
public def case16n20q817 : SourceP := .rule (.incidenceEq (.old 1150048) (.old 329557) (.old 2093056) .latest (.old 321622) 5)
public def case16n20q946 : SourceP := .rule (.fixed (.old 608792) (.old 321622) (.old 2093056) .latest (.excludeSize ⟨9,2⟩))
public def case16n20q967 : SourceP := .rule (.incidenceEq (.old 608792) (.old 321622) (.old 1970048) (.old 1150048) .latest 2)

public def case16n20load : List Ray := [⟨13,3⟩,⟨13,3⟩,⟨1,0⟩,⟨14,3⟩,⟨1,0⟩,⟨14,3⟩,⟨1,0⟩,⟨13,3⟩,⟨1,0⟩,⟨1,0⟩,⟨1,0⟩,⟨4,1⟩,⟨13,3⟩,⟨1,0⟩,⟨1,0⟩,⟨1,0⟩,⟨4,1⟩,⟨1,0⟩,⟨3,1⟩,⟨1,0⟩,⟨1,0⟩]
public def case16n20labels : List ℕ := [329557,321622,608792,1150048,1970048,2093056]
public def case16n20data : StepP :=
  ⟨[⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨4,1⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩],⟨0x4005400000000000102100000000000004010000000000001044000000000000080400000000000040700000000000008020000000000001004000000000000050000000000000004e0000000000000094000000000000011800000000000001e00000000000000050755000000000004e0560000000000094218000000000011846000000000001e078000000000001ff000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001,40,185,0x1213001400001e00000000000000000000000000000000000000000000160000001500001d000000000009002100000000000000000000180700220000000000250000000000000000000000000000000e000000000a000000200000110000000023001b0027000000190000001700001a0800000000001c0600000000000000000000000d0000000000101f0000000000000000000000000500000000000c00240f0000002600000400000b00000000030000000200010000⟩,⟨⟨0x60606060606000000000000000000000000000000000000000000,0x10101010101000000000000000000000000000000000000000000⟩,⟨0x60502050206020206060505060a0a0a0a0a0a01010301030101010d000101010d010e010e010d0d,0x1010001000100000201010101020202020202000001000100000003000000000300030003000303⟩⟩,
  .showLower 32 ⟨1,0⟩ case16n20q59 (
  .showUpper 22 ⟨7,1⟩ case16n20q60 (
  .showLower 33 ⟨1,0⟩ case16n20q65 (
  .showLower 18 ⟨2,1⟩ case16n20q71 (
  .showUpper 25 ⟨7,1⟩ case16n20q72 (
  .showLower 16 ⟨3,1⟩ case16n20q84 (
  .showUpper 23 ⟨6,1⟩ case16n20q84 (
  .showUpper 24 ⟨6,1⟩ case16n20q85 (
  .showLower 35 ⟨1,0⟩ case16n20q88 (
  .showLower 37 ⟨1,0⟩ case16n20q103 (
  .showUpper 27 ⟨5,1⟩ case16n20q147 (
  .showUpper 30 ⟨5,1⟩ case16n20q314 (
  .showUpper 34 ⟨5,1⟩ case16n20q591 (
  .showLower 31 ⟨5,2⟩ case16n20q49 (
  .split 18 ⟨2,1⟩ (
  .showUpper 31 ⟨5,2⟩ case16n20q50 (
  .split 20 ⟨0,0⟩ (
  .showLower 10 ⟨1,0⟩ case16n20q58 (
  .showUpper 32 ⟨1,0⟩ case16n20q58 (
  .showLower 35 ⟨2,0⟩ case16n20q136 (
  .showLower 6 ⟨1,0⟩ case16n20q87 (
  .showLower 36 ⟨5,1⟩ case16n20q92 (
  .showUpper 26 ⟨9,2⟩ case16n20q248 (
  .clash case16n20q792))))))) (
  .showLower 28 ⟨4,1⟩ case16n20q22 (
  .showLower 21 ⟨8,2⟩ case16n20q201 (
  .split 19 ⟨0,0⟩ (
  .showUpper 27 ⟨4,1⟩ case16n20q14 (
  .showUpper 29 ⟨4,1⟩ case16n20q32 (
  .showUpper 33 ⟨1,0⟩ case16n20q64 (
  .showUpper 21 ⟨8,2⟩ case16n20q126 (
  .showLower 27 ⟨4,1⟩ case16n20q126 (
  .showLower 29 ⟨4,1⟩ case16n20q126 (
  .showLower 30 ⟨4,1⟩ case16n20q542 (
  .showUpper 28 ⟨4,1⟩ case16n20q26 (
  .showLower 17 ⟨1,0⟩ case16n20q14 (
  .showLower 14 ⟨1,0⟩ case16n20q32 (
  .showUpper 15 ⟨0,0⟩ case16n20q22 (
  .showUpper 13 ⟨0,0⟩ case16n20q1 (
  .clash case16n20q41))))))))))))) (
  .split 15 ⟨0,0⟩ (
  .showUpper 28 ⟨4,1⟩ case16n20q23 (
  .showUpper 30 ⟨4,1⟩ case16n20q41 (
  .showUpper 35 ⟨1,0⟩ case16n20q87 (
  .showUpper 21 ⟨8,2⟩ case16n20q130 (
  .showLower 30 ⟨4,1⟩ case16n20q130 (
  .showUpper 29 ⟨4,1⟩ case16n20q35 (
  .showLower 14 ⟨1,0⟩ case16n20q41 (
  .clash case16n20q31)))))))) (
  .showLower 28 ⟨5,1⟩ case16n20q22 (
  .showUpper 21 ⟨9,2⟩ case16n20q817 (
  .clash case16n20q201))))))))) (
  .split 20 ⟨0,0⟩ (
  .showUpper 28 ⟨4,1⟩ case16n20q23 (
  .showLower 10 ⟨1,0⟩ case16n20q58 (
  .showUpper 32 ⟨1,0⟩ case16n20q58 (
  .showUpper 21 ⟨9,2⟩ case16n20q125 (
  .showUpper 21 ⟨8,2⟩ case16n20q484 (
  .showUpper 30 ⟨4,1⟩ case16n20q487 (
  .showUpper 22 ⟨6,1⟩ case16n20q60 (
  .showLower 33 ⟨2,0⟩ case16n20q135 (
  .showUpper 25 ⟨6,1⟩ case16n20q481 (
  .showUpper 27 ⟨4,1⟩ case16n20q17 (
  .showUpper 29 ⟨4,1⟩ case16n20q35 (
  .showLower 19 ⟨1,0⟩ case16n20q64 (
  .showLower 9 ⟨1,0⟩ case16n20q64 (
  .showLower 35 ⟨2,0⟩ case16n20q759 (
  .showUpper 17 ⟨0,0⟩ case16n20q13 (
  .showUpper 14 ⟨0,0⟩ case16n20q31 (
  .showUpper 7 ⟨0,0⟩ case16n20q3 (
  .showUpper 8 ⟨0,0⟩ case16n20q3 (
  .showLower 15 ⟨1,0⟩ case16n20q87 (
  .showLower 6 ⟨1,0⟩ case16n20q87 (
  .showUpper 13 ⟨0,0⟩ case16n20q40 (
  .showLower 4 ⟨1,0⟩ case16n20q102 (
  .showUpper 0 ⟨0,0⟩ case16n20q11 (
  .showUpper 2 ⟨0,0⟩ case16n20q11 (
  .showUpper 12 ⟨0,0⟩ case16n20q1 (
  .showUpper 5 ⟨0,0⟩ case16n20q5 (
  .showUpper 1 ⟨0,0⟩ case16n20q9 (
  .showUpper 3 ⟨0,0⟩ case16n20q7 (
  .matchRow [⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨3,1⟩,⟨0,0⟩,⟨3,1⟩,⟨1,0⟩,⟨0,0⟩]))))))))))))))))))))))))))))) (
  .showLower 27 ⟨4,1⟩ case16n20q13 (
  .split 19 ⟨0,0⟩ (
  .showUpper 29 ⟨4,1⟩ case16n20q32 (
  .showLower 9 ⟨1,0⟩ case16n20q64 (
  .showUpper 33 ⟨1,0⟩ case16n20q64 (
  .showUpper 21 ⟨9,2⟩ case16n20q126 (
  .showUpper 21 ⟨8,2⟩ case16n20q538 (
  .showUpper 30 ⟨4,1⟩ case16n20q541 (
  .showUpper 22 ⟨6,1⟩ case16n20q66 (
  .showLower 32 ⟨2,0⟩ case16n20q135 (
  .showUpper 25 ⟨6,1⟩ case16n20q535 (
  .showUpper 27 ⟨4,1⟩ case16n20q17 (
  .showUpper 28 ⟨4,1⟩ case16n20q26 (
  .showLower 21 ⟨8,2⟩ case16n20q147 (
  .showLower 29 ⟨4,1⟩ case16n20q126 (
  .showLower 10 ⟨1,0⟩ case16n20q58 (
  .showLower 37 ⟨2,0⟩ case16n20q967 (
  .showUpper 17 ⟨0,0⟩ case16n20q13 (
  .showUpper 15 ⟨0,0⟩ case16n20q22 (
  .showLower 14 ⟨1,0⟩ case16n20q32 (
  .showUpper 7 ⟨0,0⟩ case16n20q3 (
  .showUpper 8 ⟨0,0⟩ case16n20q3 (
  .showLower 4 ⟨1,0⟩ case16n20q102 (
  .showUpper 13 ⟨0,0⟩ case16n20q40 (
  .showLower 6 ⟨1,0⟩ case16n20q87 (
  .showUpper 12 ⟨0,0⟩ case16n20q1 (
  .showUpper 3 ⟨0,0⟩ case16n20q7 (
  .showUpper 0 ⟨0,0⟩ case16n20q11 (
  .showUpper 2 ⟨0,0⟩ case16n20q11 (
  .showUpper 1 ⟨0,0⟩ case16n20q9 (
  .showUpper 5 ⟨0,0⟩ case16n20q5 (
  .matchRow [⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨3,1⟩,⟨0,0⟩,⟨3,1⟩,⟨0,0⟩,⟨1,0⟩])))))))))))))))))))))))))))))) (
  .showUpper 17 ⟨0,0⟩ case16n20q13 (
  .showLower 27 ⟨5,1⟩ case16n20q13 (
  .showLower 21 ⟨9,2⟩ case16n20q147 (
  .split 15 ⟨0,0⟩ (
  .showUpper 28 ⟨4,1⟩ case16n20q23 (
  .showUpper 35 ⟨1,0⟩ case16n20q87 (
  .showUpper 21 ⟨9,2⟩ case16n20q130 (
  .clash case16n20q738)))) (
  .split 14 ⟨0,0⟩ (
  .showUpper 29 ⟨4,1⟩ case16n20q32 (
  .showUpper 37 ⟨1,0⟩ case16n20q102 (
  .showUpper 21 ⟨9,2⟩ case16n20q132 (
  .clash case16n20q946)))) (
  .showUpper 12 ⟨0,0⟩ case16n20q1 (
  .showUpper 13 ⟨0,0⟩ case16n20q1 (
  .showLower 21 ⟨10,2⟩ case16n20q1 (
  .showUpper 22 ⟨6,1⟩ case16n20q16 (
  .showUpper 25 ⟨6,1⟩ case16n20q43 (
  .split 10 ⟨0,0⟩ (
  .showUpper 32 ⟨1,0⟩ case16n20q58 (
  .showUpper 36 ⟨4,1⟩ case16n20q93 (
  .showUpper 26 ⟨9,2⟩ case16n20q137 (
  .showUpper 26 ⟨8,2⟩ case16n20q491 (
  .showLower 33 ⟨2,0⟩ case16n20q135 (
  .showUpper 37 ⟨1,0⟩ case16n20q505 (
  .showUpper 34 ⟨4,1⟩ case16n20q77 (
  .showLower 9 ⟨1,0⟩ case16n20q64 (
  .showLower 35 ⟨2,0⟩ case16n20q759 (
  .showUpper 4 ⟨0,0⟩ case16n20q101 (
  .showUpper 8 ⟨0,0⟩ case16n20q73 (
  .showUpper 7 ⟨0,0⟩ case16n20q3 (
  .showUpper 3 ⟨0,0⟩ case16n20q7 (
  .showLower 6 ⟨1,0⟩ case16n20q87 (
  .showUpper 1 ⟨0,0⟩ case16n20q9 (
  .showUpper 2 ⟨0,0⟩ case16n20q9 (
  .showUpper 5 ⟨0,0⟩ case16n20q5 (
  .showUpper 0 ⟨0,0⟩ case16n20q11 (
  .matchRow [⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨1,0⟩,⟨3,1⟩,⟨0,0⟩,⟨3,1⟩,⟨1,0⟩,⟨1,0⟩]))))))))))))))))))) (
  .showUpper 7 ⟨0,0⟩ case16n20q3 (
  .showUpper 8 ⟨0,0⟩ case16n20q3 (
  .showUpper 9 ⟨0,0⟩ case16n20q3 (
  .showUpper 5 ⟨0,0⟩ case16n20q5 (
  .showUpper 6 ⟨0,0⟩ case16n20q5 (
  .showLower 32 ⟨2,0⟩ case16n20q57 (
  .showUpper 34 ⟨4,1⟩ case16n20q74 (
  .showUpper 33 ⟨1,0⟩ case16n20q64 (
  .showUpper 38 ⟨4,1⟩ case16n20q108 (
  .showUpper 26 ⟨8,2⟩ case16n20q139 (
  .showUpper 39 ⟨4,1⟩ case16n20q548 (
  .showLower 37 ⟨2,0⟩ case16n20q967 (
  .showLower 4 ⟨1,0⟩ case16n20q102 (
  .showUpper 2 ⟨0,0⟩ case16n20q116 (
  .showUpper 3 ⟨0,0⟩ case16n20q7 (
  .showUpper 1 ⟨0,0⟩ case16n20q9 (
  .showUpper 0 ⟨0,0⟩ case16n20q11 (
  .matchRow [⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨1,0⟩,⟨3,1⟩,⟨0,0⟩,⟨3,1⟩,⟨1,0⟩,⟨1,0⟩])))))))))))))))))))))))))))))))))))))))))))))),
  [[⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨3,1⟩,⟨0,0⟩,⟨3,1⟩,⟨1,0⟩,⟨0,0⟩],[⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨3,1⟩,⟨0,0⟩,⟨3,1⟩,⟨0,0⟩,⟨1,0⟩],[⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨1,0⟩,⟨3,1⟩,⟨0,0⟩,⟨3,1⟩,⟨1,0⟩,⟨1,0⟩],[⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨1,0⟩,⟨3,1⟩,⟨0,0⟩,⟨3,1⟩,⟨1,0⟩,⟨1,0⟩]]⟩

public theorem case16n20ok :
    case16n20data.check series5 case16n20load case16n20labels=true := by decide +kernel

public theorem case16n20no (o : series5.Valid ι F) (h : Geometry (series5.t.val ι) F) :
    ¬NodeP F (values ι case16n20load) case16n20labels :=
  StepP.reject o h case16n20ok ⟨(ContinuesP.of_child (by decide +kernel) (case16n21no o h)),⟨(ContinuesP.of_child (by decide +kernel) (case16n22no o h)),⟨(ContinuesP.of_child (by decide +kernel) (case16n23no o h)),⟨(ContinuesP.of_child (by decide +kernel) (case16n24no o h)),trivial⟩⟩⟩⟩

public def case16n19q1 : SourceP := .link 18 [9,14,16,13,10,15,12,11] false
public def case16n19q3 : SourceP := .link 19 [5,14,7,6,16,15] false
public def case16n19q4 : SourceP := .link 19 [5,14,7,6,16,15] true
public def case16n19q5 : SourceP := .link 20 [3,7,13,4,12] false
public def case16n19q7 : SourceP := .link 21 [1,6,16,13,2,11] false
public def case16n19q9 : SourceP := .link 22 [0,10,15,4,12,2,11] false
public def case16n19q10 : SourceP := .link 22 [0,10,15,4,12,2,11] true
public def case16n19q12 : SourceP := .link 23 [14,16,15] true
public def case16n19q14 : SourceP := .rule (.triangle (.old 261632) (.old 246240) .latest)
public def case16n19q20 : SourceP := .link 24 [13,12] false
public def case16n19q21 : SourceP := .link 24 [13,12] true
public def case16n19q23 : SourceP := .rule (.triangle (.old 261632) (.old 143768) .latest)
public def case16n19q24 : SourceP := .rule (.outside (.old 261632) (.old 143768) .latest)
public def case16n19q29 : SourceP := .link 25 [16,13,11] false
public def case16n19q30 : SourceP := .link 25 [16,13,11] true
public def case16n19q33 : SourceP := .rule (.outside (.old 261632) (.old 76102) .latest)
public def case16n19q35 : SourceP := .rule (.outside (.old 76102) .latest (.old 261632))
public def case16n19q39 : SourceP := .link 26 [10,15,12,11] true
public def case16n19q47 : SourceP := .rule (.three (.old 246240) (.old 143768) .latest)
public def case16n19q48 : SourceP := .rule (.triangle (.old 246240) (.old 143768) .latest)
public def case16n19q52 : SourceP := .link 27 [6,16] true
public def case16n19q53 : SourceP := .rule (.three (.old 246240) (.old 76102) .latest)
public def case16n19q59 : SourceP := .rule (.triangle (.old 40213) .latest (.old 246240))
public def case16n19q63 : SourceP := .rule (.triangle (.old 76102) .latest (.old 143768))
public def case16n19q66 : SourceP := .link 28 [4,12] true
public def case16n19q67 : SourceP := .rule (.three (.old 143768) (.old 40213) .latest)
public def case16n19q72 : SourceP := .link 29 [2,11] true
public def case16n19q73 : SourceP := .rule (.three (.old 76102) (.old 40213) .latest)
public def case16n19q77 : SourceP := .rule (.four (.old 261632) (.old 246240) (.old 143768) .latest)
public def case16n19q78 : SourceP := .rule (.four (.old 261632) (.old 246240) (.old 76102) .latest)
public def case16n19q81 : SourceP := .rule (.four (.old 261632) (.old 143768) (.old 40213) .latest)
public def case16n19q82 : SourceP := .rule (.four (.old 261632) (.old 76102) (.old 40213) .latest)
public def case16n19q83 : SourceP := .rule (.four (.old 246240) (.old 143768) (.old 76102) .latest)
public def case16n19q84 : SourceP := .rule (.four (.old 246240) (.old 143768) (.old 40213) .latest)
public def case16n19q86 : SourceP := .rule (.four (.old 143768) (.old 76102) (.old 40213) .latest)
public def case16n19q126 : SourceP := .rule (.transfer (.old 261632) (.old 143768) (.old 246240) (.old 40213) .latest .high)
public def case16n19q188 : SourceP := .rule (.incidenceEq (.old 261632) (.old 76102) (.old 143768) .latest (.old 40213) 2)
public def case16n19q278 : SourceP := .rule (.one (.old 246240) (.old 143768) .latest (.old 40213))
public def case16n19q281 : SourceP := .rule (.fixed (.old 246240) (.old 143768) (.old 261632) .latest (.excludeSize ⟨9,2⟩))
public def case16n19q282 : SourceP := .rule (.sumLower (.old 246240) (.old 143768) (.old 261632) .latest)
public def case16n19q285 : SourceP := .rule (.transfer (.old 246240) (.old 143768) (.old 261632) .latest (.old 40213) .high)
public def case16n19q287 : SourceP := .rule (.incidenceEq (.old 246240) (.old 143768) (.old 76102) (.old 40213) .latest 0)
public def case16n19q288 : SourceP := .rule (.incidenceEq (.old 246240) (.old 143768) (.old 76102) (.old 40213) .latest 2)
public def case16n19q312 : SourceP := .rule (.incidenceEq (.old 246240) (.old 76102) (.old 143768) (.old 40213) .latest 2)

public def case16n19load : List Ray := [⟨14,3⟩,⟨14,3⟩,⟨1,0⟩,⟨14,3⟩,⟨1,0⟩,⟨14,3⟩,⟨1,0⟩,⟨1,0⟩,⟨4,1⟩,⟨13,3⟩,⟨1,0⟩,⟨1,0⟩,⟨1,0⟩,⟨4,1⟩,⟨1,0⟩,⟨3,1⟩,⟨1,0⟩,⟨1,0⟩]
public def case16n19labels : List ℕ := [40213,76102,143768,246240,261632]
public def case16n19data : StepP :=
  ⟨[⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨4,1⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩],⟨0x804000000000000101000000000000100400000000000009c0000000000000128000000000000003000000000000001c0000000000000009c1500000000000128460000000000003098000000000001c0e0000000000001fe00000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001,30,153,0x1c0000000000070000000000000000000c001b0000000015000000000a001108000000000000000000000017000000000000000d000000000000000000000000000000000000061d0000000b00000000000910120000181400000000001900000000000000000500000000000f0016000000000000000400000e0000001303000000021a010000⟩,⟨⟨0x606060606000000000000000000000000000000000000,0x101010101000000000000000000000000000000000000⟩,⟨0x20202060605050a0a0a0a0a00010301040101010d0001010e010e010e0e,0x10101010202020202000001000100000003000000030003000303⟩⟩,
  .showLower 7 ⟨1,0⟩ case16n19q47 (
  .showUpper 19 ⟨6,1⟩ case16n19q48 (
  .showUpper 20 ⟨6,1⟩ case16n19q48 (
  .showLower 27 ⟨1,0⟩ case16n19q53 (
  .showLower 15 ⟨2,1⟩ case16n19q59 (
  .showLower 13 ⟨3,1⟩ case16n19q63 (
  .showLower 28 ⟨1,0⟩ case16n19q67 (
  .showLower 29 ⟨1,0⟩ case16n19q73 (
  .showUpper 22 ⟨6,1⟩ case16n19q278 (
  .showUpper 21 ⟨6,1⟩ case16n19q287 (
  .showUpper 29 ⟨1,0⟩ case16n19q288 (
  .showUpper 25 ⟨5,1⟩ case16n19q35 (
  .split 13 ⟨3,1⟩ (
  .showUpper 24 ⟨4,1⟩ case16n19q21 (
  .showLower 27 ⟨2,0⟩ case16n19q83 (
  .showLower 28 ⟨2,0⟩ case16n19q86 (
  .showLower 24 ⟨4,1⟩ case16n19q188 (
  .showUpper 18 ⟨9,2⟩ case16n19q23 (
  .showLower 6 ⟨1,0⟩ case16n19q52 (
  .showLower 16 ⟨1,0⟩ case16n19q52 (
  .showLower 4 ⟨1,0⟩ case16n19q66 (
  .showLower 12 ⟨1,0⟩ case16n19q66 (
  .showUpper 18 ⟨8,2⟩ case16n19q281 (
  .showUpper 3 ⟨0,0⟩ case16n19q5 (
  .showUpper 25 ⟨4,1⟩ case16n19q33 (
  .showUpper 11 ⟨0,0⟩ case16n19q29 (
  .showLower 2 ⟨1,0⟩ case16n19q72 (
  .showUpper 1 ⟨0,0⟩ case16n19q7 (
  .split 15 ⟨2,1⟩ (
  .showLower 18 ⟨8,2⟩ case16n19q126 (
  .showLower 23 ⟨4,1⟩ case16n19q77 (
  .showLower 26 ⟨4,1⟩ case16n19q82 (
  .showLower 14 ⟨1,0⟩ case16n19q12 (
  .showLower 10 ⟨1,0⟩ case16n19q39 (
  .clash case16n19q1)))))) (
  .showUpper 9 ⟨0,0⟩ case16n19q1 (
  .showUpper 14 ⟨0,0⟩ case16n19q1 (
  .showUpper 10 ⟨0,0⟩ case16n19q1 (
  .showUpper 5 ⟨0,0⟩ case16n19q3 (
  .showUpper 0 ⟨0,0⟩ case16n19q9 (
  .matchRow [⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨1,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨3,1⟩,⟨0,0⟩,⟨3,1⟩,⟨1,0⟩,⟨0,0⟩])))))))))))))))))))))) (
  .split 15 ⟨2,1⟩ (
  .showUpper 23 ⟨4,1⟩ case16n19q12 (
  .showLower 28 ⟨2,0⟩ case16n19q84 (
  .showUpper 18 ⟨9,2⟩ case16n19q14 (
  .showLower 24 ⟨5,1⟩ case16n19q188 (
  .showLower 18 ⟨9,2⟩ case16n19q24 (
  .clash case16n19q281)))))) (
  .split 11 ⟨0,0⟩ (
  .showLower 2 ⟨1,0⟩ case16n19q72 (
  .split 16 ⟨0,0⟩ (
  .showUpper 23 ⟨4,1⟩ case16n19q12 (
  .showUpper 25 ⟨4,1⟩ case16n19q30 (
  .showLower 6 ⟨1,0⟩ case16n19q52 (
  .showUpper 27 ⟨1,0⟩ case16n19q52 (
  .showUpper 18 ⟨8,2⟩ case16n19q78 (
  .showUpper 5 ⟨1,0⟩ case16n19q3 (
  .showUpper 1 ⟨0,0⟩ case16n19q7 (
  .showUpper 28 ⟨1,0⟩ case16n19q312 (
  .showUpper 24 ⟨4,1⟩ case16n19q24 (
  .showUpper 12 ⟨0,0⟩ case16n19q20 (
  .showLower 4 ⟨1,0⟩ case16n19q66 (
  .showUpper 3 ⟨0,0⟩ case16n19q5 (
  .showUpper 0 ⟨1,0⟩ case16n19q9 (
  .split 14 ⟨0,0⟩ (
  .showLower 5 ⟨1,0⟩ case16n19q4 (
  .showUpper 23 ⟨3,1⟩ case16n19q12 (
  .showUpper 18 ⟨7,2⟩ case16n19q77 (
  .showUpper 9 ⟨0,0⟩ case16n19q1 (
  .showUpper 10 ⟨0,0⟩ case16n19q1 (
  .showLower 0 ⟨1,0⟩ case16n19q10 (
  .matchRow [⟨1,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨1,0⟩,⟨1,0⟩,⟨1,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨4,1⟩,⟨0,0⟩,⟨3,1⟩,⟨0,0⟩,⟨0,0⟩]))))))) (
  .showUpper 10 ⟨0,0⟩ case16n19q1 (
  .showLower 18 ⟨8,2⟩ case16n19q1 (
  .showUpper 26 ⟨3,1⟩ case16n19q39 (
  .clash case16n19q81)))))))))))))))))) (
  .showLower 25 ⟨5,1⟩ case16n19q29 (
  .showLower 18 ⟨9,2⟩ case16n19q33 (
  .showLower 18 ⟨10,2⟩ case16n19q281 (
  .showLower 23 ⟨5,1⟩ case16n19q282 (
  .showLower 26 ⟨5,1⟩ case16n19q285 (
  .showLower 10 ⟨1,0⟩ case16n19q39 (
  .showLower 12 ⟨1,0⟩ case16n19q39 (
  .showLower 14 ⟨1,0⟩ case16n19q12 (
  .clash case16n19q1))))))))))) (
  .showUpper 16 ⟨0,0⟩ case16n19q29 (
  .showLower 25 ⟨5,1⟩ case16n19q29 (
  .showLower 18 ⟨9,2⟩ case16n19q33 (
  .showLower 18 ⟨10,2⟩ case16n19q281 (
  .showLower 23 ⟨5,1⟩ case16n19q282 (
  .clash case16n19q12)))))))))))))))))))),
  [[⟨1,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨1,0⟩,⟨1,0⟩,⟨1,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨4,1⟩,⟨0,0⟩,⟨3,1⟩,⟨0,0⟩,⟨0,0⟩],[⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨1,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨3,1⟩,⟨0,0⟩,⟨3,1⟩,⟨1,0⟩,⟨0,0⟩]]⟩

public theorem case16n19ok :
    case16n19data.check series5 case16n19load case16n19labels=true := by decide +kernel

public theorem case16n19no (o : series5.Valid ι F) (h : Geometry (series5.t.val ι) F) :
    ¬NodeP F (values ι case16n19load) case16n19labels :=
  StepP.reject o h case16n19ok ⟨(ContinuesP.of_child (by decide +kernel) (case16n20no o h)),⟨(ContinuesP.of_child (by decide +kernel) (case16n25no o h)),trivial⟩⟩

public def case16n18q1 : SourceP := .link 22 [12,18,16,13,15,21,17,19,14] false
public def case16n18q3 : SourceP := .link 23 [6,18,10,7,21,19,9] false
public def case16n18q5 : SourceP := .link 24 [4,16,10,15,21,17,5,9] false
public def case16n18q11 : SourceP := .link 27 [0,7,21,17,19,5,9,3,14] false
public def case16n18q14 : SourceP := .link 28 [18,21,19] true
public def case16n18q16 : SourceP := .rule (.triangle (.old 4190208) (.old 3936192) .latest)
public def case16n18q17 : SourceP := .rule (.outside (.old 4190208) (.old 3936192) .latest)
public def case16n18q22 : SourceP := .link 29 [16,15,21,17] false
public def case16n18q23 : SourceP := .link 29 [16,15,21,17] true
public def case16n18q26 : SourceP := .rule (.outside (.old 4190208) (.old 2330160) .latest)
public def case16n18q31 : SourceP := .link 30 [16,17,14] false
public def case16n18q32 : SourceP := .link 30 [16,17,14] true
public def case16n18q34 : SourceP := .rule (.triangle (.old 4190208) (.old 1264908) .latest)
public def case16n18q35 : SourceP := .rule (.outside (.old 4190208) (.old 1264908) .latest)
public def case16n18q41 : SourceP := .link 31 [13,15,19,14] true
public def case16n18q49 : SourceP := .link 32 [21,17,19,14] false
public def case16n18q50 : SourceP := .link 32 [21,17,19,14] true
public def case16n18q58 : SourceP := .link 33 [10,21,9] true
public def case16n18q63 : SourceP := .rule (.three (.old 3936192) (.old 1264908) .latest)
public def case16n18q64 : SourceP := .rule (.triangle (.old 3936192) (.old 1264908) .latest)
public def case16n18q68 : SourceP := .link 34 [19,9] true
public def case16n18q71 : SourceP := .rule (.triangle (.old 1632810) .latest (.old 3936192))
public def case16n18q74 : SourceP := .link 35 [7,21,19,9] true
public def case16n18q76 : SourceP := .rule (.triangle (.old 3936192) (.old 2769833) .latest)
public def case16n18q83 : SourceP := .link 36 [16,10,17] true
public def case16n18q86 : SourceP := .rule (.triangle (.old 1264908) .latest (.old 2330160))
public def case16n18q91 : SourceP := .link 37 [15,5,9] true
public def case16n18q92 : SourceP := .rule (.three (.old 2330160) (.old 1632810) .latest)
public def case16n18q93 : SourceP := .rule (.triangle (.old 2330160) (.old 1632810) .latest)
public def case16n18q96 : SourceP := .link 38 [21,17,5,9] false
public def case16n18q97 : SourceP := .link 38 [21,17,5,9] true
public def case16n18q100 : SourceP := .rule (.outside (.old 2330160) (.old 2769833) .latest)
public def case16n18q106 : SourceP := .link 39 [3,14] true
public def case16n18q107 : SourceP := .rule (.three (.old 1264908) (.old 1632810) .latest)
public def case16n18q111 : SourceP := .link 40 [17,3,14] false
public def case16n18q112 : SourceP := .link 40 [17,3,14] true
public def case16n18q114 : SourceP := .rule (.triangle (.old 1264908) (.old 2769833) .latest)
public def case16n18q115 : SourceP := .rule (.outside (.old 1264908) (.old 2769833) .latest)
public def case16n18q120 : SourceP := .link 41 [19,5,9,3,14] false
public def case16n18q124 : SourceP := .rule (.outside (.old 1632810) (.old 2769833) .latest)
public def case16n18q130 : SourceP := .rule (.four (.old 4190208) (.old 3936192) (.old 1264908) .latest)
public def case16n18q132 : SourceP := .link 42 [21,19] false
public def case16n18q138 : SourceP := .rule (.four (.old 4190208) (.old 2330160) (.old 1632810) .latest)
public def case16n18q139 : SourceP := .link 44 [21,17] false
public def case16n18q142 : SourceP := .rule (.four (.old 4190208) (.old 1264908) (.old 1632810) .latest)
public def case16n18q143 : SourceP := .link 45 [17,14] false
public def case16n18q146 : SourceP := .link 46 [19,14] false
public def case16n18q150 : SourceP := .rule (.four (.old 3936192) (.old 2330160) (.old 1632810) .latest)
public def case16n18q154 : SourceP := .rule (.four (.old 3936192) (.old 1264908) (.old 1632810) .latest)
public def case16n18q155 : SourceP := .rule (.four (.old 3936192) (.old 1264908) (.old 2769833) .latest)
public def case16n18q157 : SourceP := .rule (.four (.old 2330160) (.old 1264908) (.old 1632810) .latest)
public def case16n18q166 : SourceP := .rule (.transfer (.old 4190208) (.old 3936192) (.old 2330160) (.old 1264908) .latest .high)
public def case16n18q215 : SourceP := .rule (.transfer (.old 4190208) (.old 2330160) (.old 3936192) (.old 1632810) .latest .high)
public def case16n18q258 : SourceP := .rule (.incidenceEq (.old 4190208) (.old 2330160) (.old 2769833) .latest (.old 3936192) 5)
public def case16n18q291 : SourceP := .rule (.incidenceEq (.old 4190208) (.old 1264908) (.old 2769833) .latest (.old 3936192) 5)
public def case16n18q471 : SourceP := .rule (.one (.old 3936192) (.old 1264908) .latest (.old 1632810))
public def case16n18q473 : SourceP := .rule (.fixed (.old 3936192) (.old 1264908) (.old 4190208) .latest .high)
public def case16n18q474 : SourceP := .rule (.fixed (.old 3936192) (.old 1264908) (.old 4190208) .latest (.excludeSize ⟨9,2⟩))
public def case16n18q475 : SourceP := .rule (.sumLower (.old 3936192) (.old 1264908) (.old 4190208) .latest)
public def case16n18q480 : SourceP := .rule (.fixed (.old 3936192) (.old 1264908) (.old 2769833) .latest .high)
public def case16n18q481 : SourceP := .rule (.fixed (.old 3936192) (.old 1264908) (.old 2769833) .latest (.excludeSize ⟨9,2⟩))
public def case16n18q483 : SourceP := .rule (.sumUpper (.old 3936192) (.old 1264908) (.old 2769833) .latest)
public def case16n18q484 : SourceP := .rule (.transfer (.old 3936192) (.old 1264908) (.old 2769833) .latest (.old 1632810) .low)
public def case16n18q602 : SourceP := .rule (.incidenceEq (.old 3936192) .latest (.old 4190208) (.old 2769833) (.old 1264908) 2)
public def case16n18q632 : SourceP := .rule (.incidenceEq (.old 3936192) .latest (.old 1632810) (.old 2769833) (.old 1264908) 2)
public def case16n18q918 : SourceP := .rule (.fixed (.old 1632810) .latest (.old 2330160) (.old 1264908) .high)
public def case16n18q958 : SourceP := .rule (.incidenceEq (.old 1632810) .latest (.old 4190208) (.old 2769833) (.old 2330160) 2)
public def case16n18q961 : SourceP := .rule (.incidenceEq (.old 1632810) .latest (.old 4190208) (.old 2769833) (.old 1264908) 2)

public def case16n18load : List Ray := [⟨14,3⟩,⟨14,3⟩,⟨14,3⟩,⟨1,0⟩,⟨14,3⟩,⟨1,0⟩,⟨13,3⟩,⟨1,0⟩,⟨1,0⟩,⟨1,0⟩,⟨1,0⟩,⟨3,1⟩,⟨13,3⟩,⟨1,0⟩,⟨1,0⟩,⟨1,0⟩,⟨1,0⟩,⟨3,1⟩,⟨2,0⟩,⟨2,1⟩,⟨1,0⟩,⟨1,0⟩]
public def case16n18labels : List ℕ := [2769833,1632810,1264908,2330160,3936192,4190208]
public def case16n18data : StepP :=
  ⟨[⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨3,1⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩],⟨0x22000000000002002000000000000084000000000000002400000000000002200000000000000030000000000000028000000000000000842280000000000024008000000000000400800000000002202200000000000008220000000000003040000000000002802800000000000080200000000000020060000000000002a4000000000000008e0000000000000034000000000000023800000000000002c000000000000002a42a9000000000008e22a000000000003440c000000000023863000000000002c06c000000000002ff0000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001,49,237,0x1b00000000000000000000002a00000000002f00002400000000000000000000000000160000000000000000002c00000000000000000000150000000000000000001e000000000000000000000000290b0000230000000000000000000000001d2b0d002500000007000000100000000000000000001a000000000000000000000000000000000000000000000000001400000000002200000000000a2e170000003000000c000006000f180000000000000021000028000000000013002d000027090000001f00050e000000000020000012002608001904000000001100000300001c0200010000⟩,⟨⟨0x6060606060600000000000000000000000000000000000000000000,0x1010101010100000000000000000000000000000000000000000000⟩,⟨0x202030404040306050206030505030307050506050a0a0a0a0a0a0100020203010101010d00010100010d010e010e0e0e,0x101010101010100010001010100020101010102020202020200000100010000000003000000000003000300030303⟩⟩,
  .showLower 10 ⟨1,0⟩ case16n18q63 (
  .showUpper 23 ⟨6,1⟩ case16n18q64 (
  .showUpper 25 ⟨6,1⟩ case16n18q64 (
  .showLower 34 ⟨2,1⟩ case16n18q71 (
  .showLower 36 ⟨3,1⟩ case16n18q86 (
  .showLower 37 ⟨1,0⟩ case16n18q92 (
  .showLower 39 ⟨1,0⟩ case16n18q107 (
  .showUpper 26 ⟨6,1⟩ case16n18q471 (
  .showLower 19 ⟨1,1⟩ case16n18q68 (
  .showLower 17 ⟨1,1⟩ case16n18q83 (
  .split 21 ⟨0,0⟩ (
  .showUpper 28 ⟨4,1⟩ case16n18q14 (
  .showUpper 35 ⟨4,1⟩ case16n18q74 (
  .showUpper 22 ⟨9,2⟩ case16n18q16 (
  .showUpper 27 ⟨9,2⟩ case16n18q76 (
  .showUpper 22 ⟨8,2⟩ case16n18q474 (
  .showUpper 27 ⟨8,2⟩ case16n18q481 (
  .showUpper 41 ⟨4,1⟩ case16n18q484 (
  .showUpper 30 ⟨4,1⟩ case16n18q35 (
  .showUpper 40 ⟨4,1⟩ case16n18q115 (
  .split 19 ⟨1,1⟩ (
  .showUpper 28 ⟨3,1⟩ case16n18q14 (
  .showLower 9 ⟨1,0⟩ case16n18q68 (
  .showUpper 34 ⟨2,1⟩ case16n18q68 (
  .showUpper 35 ⟨3,1⟩ case16n18q74 (
  .showUpper 22 ⟨7,2⟩ case16n18q130 (
  .showLower 39 ⟨2,0⟩ case16n18q154 (
  .showLower 3 ⟨1,0⟩ case16n18q106 (
  .showLower 14 ⟨1,0⟩ case16n18q106 (
  .showUpper 5 ⟨0,0⟩ case16n18q120 (
  .showLower 41 ⟨4,1⟩ case16n18q120 (
  .showLower 27 ⟨7,2⟩ case16n18q124 (
  .showUpper 17 ⟨2,1⟩ case16n18q111 (
  .showLower 40 ⟨4,1⟩ case16n18q155 (
  .showLower 17 ⟨2,1⟩ case16n18q112 (
  .split 15 ⟨0,0⟩ (
  .showUpper 29 ⟨3,1⟩ case16n18q23 (
  .showUpper 31 ⟨3,1⟩ case16n18q41 (
  .showUpper 37 ⟨1,0⟩ case16n18q91 (
  .showUpper 22 ⟨6,2⟩ case16n18q138 (
  .showLower 36 ⟨4,1⟩ case16n18q157 (
  .showUpper 30 ⟨3,1⟩ case16n18q35 (
  .showLower 16 ⟨1,0⟩ case16n18q83 (
  .clash case16n18q31)))))))) (
  .showLower 29 ⟨3,1⟩ case16n18q22 (
  .split 16 ⟨0,0⟩ (
  .showUpper 30 ⟨3,1⟩ case16n18q32 (
  .showUpper 36 ⟨3,1⟩ case16n18q83 (
  .showUpper 22 ⟨6,2⟩ case16n18q130 (
  .showUpper 24 ⟨6,1⟩ case16n18q86 (
  .showUpper 18 ⟨1,0⟩ case16n18q1 (
  .showLower 22 ⟨6,2⟩ case16n18q215 (
  .showLower 28 ⟨3,1⟩ case16n18q473 (
  .clash case16n18q14)))))))) (
  .showUpper 18 ⟨1,0⟩ case16n18q1 (
  .showLower 30 ⟨4,1⟩ case16n18q31 (
  .showUpper 28 ⟨2,1⟩ case16n18q14 (
  .showLower 22 ⟨7,2⟩ case16n18q35 (
  .clash case16n18q130)))))))))))))))))))))) (
  .split 14 ⟨0,0⟩ (
  .showLower 3 ⟨1,0⟩ case16n18q106 (
  .showUpper 39 ⟨1,0⟩ case16n18q106 (
  .showLower 34 ⟨3,1⟩ case16n18q154 (
  .showLower 37 ⟨2,0⟩ case16n18q918 (
  .showLower 41 ⟨4,1⟩ case16n18q632 (
  .showLower 9 ⟨1,0⟩ case16n18q68 (
  .showUpper 5 ⟨0,0⟩ case16n18q120 (
  .showLower 27 ⟨7,2⟩ case16n18q124 (
  .showLower 40 ⟨3,1⟩ case16n18q155 (
  .showLower 15 ⟨1,0⟩ case16n18q91 (
  .showUpper 37 ⟨2,0⟩ case16n18q91 (
  .showLower 17 ⟨2,1⟩ case16n18q112 (
  .showLower 36 ⟨4,1⟩ case16n18q157 (
  .split 17 ⟨2,1⟩ (
  .showUpper 30 ⟨3,1⟩ case16n18q32 (
  .showLower 16 ⟨1,0⟩ case16n18q83 (
  .showUpper 36 ⟨4,1⟩ case16n18q83 (
  .showLower 29 ⟨4,1⟩ case16n18q22 (
  .showUpper 22 ⟨7,2⟩ case16n18q130 (
  .showUpper 18 ⟨1,0⟩ case16n18q1 (
  .showUpper 24 ⟨6,1⟩ case16n18q157 (
  .showLower 22 ⟨7,2⟩ case16n18q26 (
  .showUpper 28 ⟨3,1⟩ case16n18q14 (
  .clash case16n18q130)))))))))) (
  .showLower 22 ⟨6,2⟩ case16n18q1 (
  .showLower 28 ⟨3,1⟩ case16n18q473 (
  .showLower 18 ⟨1,0⟩ case16n18q14 (
  .showLower 22 ⟨7,2⟩ case16n18q1 (
  .split 16 ⟨0,0⟩ (
  .showUpper 30 ⟨3,1⟩ case16n18q32 (
  .showUpper 22 ⟨7,2⟩ case16n18q130 (
  .showLower 28 ⟨4,1⟩ case16n18q130 (
  .showUpper 18 ⟨1,0⟩ case16n18q1 (
  .clash case16n18q14))))) (
  .showUpper 18 ⟨1,0⟩ case16n18q1 (
  .showLower 22 ⟨8,2⟩ case16n18q1 (
  .showUpper 28 ⟨3,1⟩ case16n18q14 (
  .clash case16n18q130))))))))))))))))))))))) (
  .showLower 46 ⟨3,1⟩ case16n18q146 (
  .split 17 ⟨2,1⟩ (
  .showUpper 36 ⟨4,1⟩ case16n18q83 (
  .split 17 ⟨1,1⟩ (
  .showUpper 32 ⟨4,2⟩ case16n18q50 (
  .showLower 37 ⟨2,0⟩ case16n18q958 (
  .showLower 39 ⟨2,0⟩ case16n18q961 (
  .showLower 3 ⟨1,0⟩ case16n18q106 (
  .showUpper 5 ⟨0,0⟩ case16n18q120 (
  .showUpper 9 ⟨0,0⟩ case16n18q120 (
  .clash case16n18q91))))))) (
  .split 9 ⟨0,0⟩ (
  .showUpper 33 ⟨1,0⟩ case16n18q58 (
  .showUpper 34 ⟨2,1⟩ case16n18q68 (
  .showLower 37 ⟨2,0⟩ case16n18q150 (
  .showLower 39 ⟨2,0⟩ case16n18q154 (
  .showLower 5 ⟨1,0⟩ case16n18q91 (
  .showLower 3 ⟨1,0⟩ case16n18q106 (
  .clash case16n18q120))))))) (
  .showUpper 5 ⟨0,0⟩ case16n18q120 (
  .showUpper 3 ⟨0,0⟩ case16n18q120 (
  .showUpper 37 ⟨2,0⟩ case16n18q91 (
  .showUpper 39 ⟨1,0⟩ case16n18q106 (
  .showLower 36 ⟨4,1⟩ case16n18q157 (
  .showLower 37 ⟨2,0⟩ case16n18q157 (
  .showLower 16 ⟨1,0⟩ case16n18q83 (
  .showLower 15 ⟨1,0⟩ case16n18q91 (
  .showUpper 18 ⟨1,0⟩ case16n18q1 (
  .showLower 22 ⟨7,2⟩ case16n18q1 (
  .showLower 28 ⟨3,1⟩ case16n18q130 (
  .showLower 18 ⟨1,0⟩ case16n18q14 (
  .showUpper 28 ⟨3,1⟩ case16n18q14 (
  .showLower 22 ⟨8,2⟩ case16n18q1 (
  .clash case16n18q130)))))))))))))))))) (
  .showUpper 16 ⟨0,0⟩ case16n18q31 (
  .showLower 30 ⟨4,1⟩ case16n18q31 (
  .showUpper 36 ⟨4,1⟩ case16n18q83 (
  .showUpper 3 ⟨0,0⟩ case16n18q111 (
  .showLower 22 ⟨7,2⟩ case16n18q35 (
  .showLower 28 ⟨3,1⟩ case16n18q130 (
  .showUpper 39 ⟨1,0⟩ case16n18q106 (
  .showLower 18 ⟨1,0⟩ case16n18q14 (
  .showLower 34 ⟨3,1⟩ case16n18q154 (
  .showLower 37 ⟨2,0⟩ case16n18q157 (
  .showLower 9 ⟨1,0⟩ case16n18q68 (
  .showUpper 5 ⟨0,0⟩ case16n18q120 (
  .showLower 15 ⟨1,0⟩ case16n18q91 (
  .showUpper 18 ⟨1,0⟩ case16n18q1 (
  .showLower 22 ⟨8,2⟩ case16n18q1 (
  .showUpper 28 ⟨3,1⟩ case16n18q14 (
  .clash case16n18q130)))))))))))))))))))))))))))))) (
  .split 19 ⟨1,1⟩ (
  .showUpper 28 ⟨4,1⟩ case16n18q14 (
  .showLower 9 ⟨1,0⟩ case16n18q68 (
  .showUpper 34 ⟨2,1⟩ case16n18q68 (
  .showUpper 35 ⟨4,1⟩ case16n18q74 (
  .showUpper 22 ⟨9,2⟩ case16n18q16 (
  .showLower 39 ⟨2,0⟩ case16n18q154 (
  .showUpper 27 ⟨9,2⟩ case16n18q76 (
  .showUpper 22 ⟨8,2⟩ case16n18q474 (
  .showLower 3 ⟨1,0⟩ case16n18q106 (
  .showLower 14 ⟨1,0⟩ case16n18q106 (
  .showUpper 27 ⟨8,2⟩ case16n18q481 (
  .showUpper 40 ⟨4,1⟩ case16n18q115 (
  .showUpper 41 ⟨4,1⟩ case16n18q124 (
  .showUpper 17 ⟨2,1⟩ case16n18q111 (
  .showUpper 5 ⟨0,0⟩ case16n18q120 (
  .showUpper 36 ⟨4,1⟩ case16n18q83 (
  .showUpper 24 ⟨7,1⟩ case16n18q86 (
  .showUpper 29 ⟨4,1⟩ case16n18q215 (
  .split 17 ⟨1,1⟩ (
  .showUpper 30 ⟨3,1⟩ case16n18q32 (
  .showLower 16 ⟨1,0⟩ case16n18q83 (
  .showUpper 36 ⟨3,1⟩ case16n18q83 (
  .showUpper 22 ⟨7,2⟩ case16n18q130 (
  .showLower 29 ⟨3,1⟩ case16n18q22 (
  .showUpper 24 ⟨6,1⟩ case16n18q86 (
  .showLower 37 ⟨2,0⟩ case16n18q157 (
  .showUpper 28 ⟨3,1⟩ case16n18q166 (
  .showLower 22 ⟨6,2⟩ case16n18q215 (
  .showLower 28 ⟨3,1⟩ case16n18q473 (
  .showLower 15 ⟨1,0⟩ case16n18q91 (
  .showLower 18 ⟨1,0⟩ case16n18q14 (
  .showUpper 22 ⟨6,2⟩ case16n18q130 (
  .clash case16n18q1)))))))))))))) (
  .split 15 ⟨0,0⟩ (
  .showUpper 31 ⟨3,1⟩ case16n18q41 (
  .showUpper 37 ⟨1,0⟩ case16n18q91 (
  .showUpper 22 ⟨7,2⟩ case16n18q138 (
  .showUpper 24 ⟨6,1⟩ case16n18q93 (
  .showLower 36 ⟨4,1⟩ case16n18q157 (
  .showUpper 29 ⟨3,1⟩ case16n18q215 (
  .showLower 16 ⟨1,0⟩ case16n18q83 (
  .clash case16n18q22)))))))) (
  .showUpper 16 ⟨0,0⟩ case16n18q22 (
  .showLower 29 ⟨4,1⟩ case16n18q22 (
  .showLower 22 ⟨7,2⟩ case16n18q215 (
  .showUpper 30 ⟨3,1⟩ case16n18q32 (
  .showUpper 36 ⟨3,1⟩ case16n18q83 (
  .showUpper 22 ⟨7,2⟩ case16n18q130 (
  .showLower 28 ⟨4,1⟩ case16n18q130 (
  .clash case16n18q166)))))))))))))))))))))))))))) (
  .showLower 42 ⟨3,1⟩ case16n18q132 (
  .showLower 32 ⟨5,2⟩ case16n18q602 (
  .split 14 ⟨0,0⟩ (
  .showUpper 30 ⟨4,1⟩ case16n18q32 (
  .showUpper 31 ⟨4,1⟩ case16n18q41 (
  .showLower 17 ⟨2,1⟩ case16n18q50 (
  .showLower 3 ⟨1,0⟩ case16n18q106 (
  .showUpper 39 ⟨1,0⟩ case16n18q106 (
  .showUpper 40 ⟨4,1⟩ case16n18q112 (
  .showUpper 22 ⟨9,2⟩ case16n18q142 (
  .showLower 34 ⟨3,1⟩ case16n18q154 (
  .showLower 37 ⟨2,0⟩ case16n18q918 (
  .showUpper 27 ⟨9,2⟩ case16n18q114 (
  .showUpper 22 ⟨8,2⟩ case16n18q474 (
  .showUpper 27 ⟨8,2⟩ case16n18q481 (
  .showLower 9 ⟨1,0⟩ case16n18q68 (
  .showUpper 41 ⟨4,1⟩ case16n18q124 (
  .showUpper 28 ⟨4,1⟩ case16n18q17 (
  .showUpper 5 ⟨0,0⟩ case16n18q120 (
  .showLower 15 ⟨1,0⟩ case16n18q91 (
  .showUpper 37 ⟨2,0⟩ case16n18q91 (
  .showUpper 24 ⟨7,1⟩ case16n18q93 (
  .showLower 36 ⟨4,1⟩ case16n18q157 (
  .split 17 ⟨2,1⟩ (
  .showLower 16 ⟨1,0⟩ case16n18q83 (
  .showUpper 36 ⟨4,1⟩ case16n18q83 (
  .showLower 24 ⟨7,1⟩ case16n18q5 (
  .clash case16n18q157)))) (
  .showUpper 16 ⟨0,0⟩ case16n18q5 (
  .showLower 29 ⟨5,1⟩ case16n18q22 (
  .showUpper 30 ⟨3,1⟩ case16n18q32 (
  .showLower 22 ⟨8,2⟩ case16n18q26 (
  .clash case16n18q130)))))))))))))))))))))))))) (
  .split 17 ⟨2,1⟩ (
  .showUpper 30 ⟨4,1⟩ case16n18q32 (
  .showUpper 36 ⟨4,1⟩ case16n18q83 (
  .showUpper 40 ⟨4,1⟩ case16n18q112 (
  .showUpper 22 ⟨9,2⟩ case16n18q34 (
  .showUpper 24 ⟨7,1⟩ case16n18q86 (
  .showUpper 27 ⟨9,2⟩ case16n18q114 (
  .showUpper 22 ⟨8,2⟩ case16n18q474 (
  .showUpper 27 ⟨8,2⟩ case16n18q481 (
  .showUpper 41 ⟨4,1⟩ case16n18q484 (
  .showUpper 28 ⟨4,1⟩ case16n18q17 (
  .split 17 ⟨1,1⟩ (
  .showUpper 30 ⟨3,1⟩ case16n18q32 (
  .showLower 16 ⟨1,0⟩ case16n18q83 (
  .showUpper 36 ⟨3,1⟩ case16n18q83 (
  .showUpper 22 ⟨7,2⟩ case16n18q130 (
  .showLower 37 ⟨2,0⟩ case16n18q157 (
  .showUpper 28 ⟨3,1⟩ case16n18q166 (
  .showUpper 22 ⟨6,2⟩ case16n18q130 (
  .showUpper 15 ⟨0,0⟩ case16n18q1 (
  .showLower 5 ⟨1,0⟩ case16n18q91 (
  .showLower 9 ⟨1,0⟩ case16n18q91 (
  .clash case16n18q120))))))))))) (
  .split 9 ⟨0,0⟩ (
  .showUpper 34 ⟨2,1⟩ case16n18q68 (
  .showLower 39 ⟨2,0⟩ case16n18q154 (
  .showUpper 29 ⟨4,1⟩ case16n18q215 (
  .showLower 3 ⟨1,0⟩ case16n18q106 (
  .showUpper 5 ⟨0,0⟩ case16n18q120 (
  .showLower 15 ⟨1,0⟩ case16n18q91 (
  .showUpper 37 ⟨1,0⟩ case16n18q91 (
  .showUpper 16 ⟨0,0⟩ case16n18q22 (
  .showLower 29 ⟨4,1⟩ case16n18q22 (
  .showUpper 24 ⟨6,1⟩ case16n18q93 (
  .showLower 22 ⟨8,2⟩ case16n18q215 (
  .showLower 30 ⟨4,1⟩ case16n18q475 (
  .clash case16n18q32))))))))))))) (
  .showUpper 5 ⟨0,0⟩ case16n18q120 (
  .showUpper 3 ⟨0,0⟩ case16n18q120 (
  .showUpper 37 ⟨2,0⟩ case16n18q91 (
  .showUpper 39 ⟨1,0⟩ case16n18q106 (
  .showUpper 24 ⟨6,1⟩ case16n18q157 (
  .showLower 36 ⟨4,1⟩ case16n18q157 (
  .showLower 37 ⟨2,0⟩ case16n18q157 (
  .showUpper 29 ⟨4,1⟩ case16n18q26 (
  .showLower 16 ⟨1,0⟩ case16n18q83 (
  .showLower 15 ⟨1,0⟩ case16n18q91 (
  .clash case16n18q22))))))))))))))))))))))) (
  .showLower 32 ⟨7,2⟩ case16n18q49 (
  .showLower 44 ⟨4,1⟩ case16n18q139 (
  .showLower 45 ⟨4,1⟩ case16n18q143 (
  .split 9 ⟨0,0⟩ (
  .showUpper 34 ⟨2,1⟩ case16n18q68 (
  .showUpper 35 ⟨4,1⟩ case16n18q74 (
  .showLower 39 ⟨2,0⟩ case16n18q154 (
  .showUpper 27 ⟨9,2⟩ case16n18q76 (
  .showLower 3 ⟨1,0⟩ case16n18q106 (
  .showLower 27 ⟨8,2⟩ case16n18q11 (
  .showUpper 27 ⟨8,2⟩ case16n18q481 (
  .showLower 40 ⟨5,1⟩ case16n18q111 (
  .showLower 35 ⟨4,1⟩ case16n18q480 (
  .clash case16n18q483)))))))))) (
  .showUpper 18 ⟨1,0⟩ case16n18q3 (
  .showLower 38 ⟨5,1⟩ case16n18q96 (
  .showUpper 28 ⟨4,1⟩ case16n18q14 (
  .showUpper 22 ⟨9,2⟩ case16n18q16 (
  .showUpper 22 ⟨8,2⟩ case16n18q474 (
  .showUpper 30 ⟨4,1⟩ case16n18q35 (
  .showUpper 16 ⟨0,0⟩ case16n18q31 (
  .showUpper 36 ⟨4,1⟩ case16n18q83 (
  .showUpper 24 ⟨7,1⟩ case16n18q86 (
  .split 15 ⟨0,0⟩ (
  .split 5 ⟨0,0⟩ (
  .showUpper 37 ⟨1,0⟩ case16n18q91 (
  .showUpper 38 ⟨5,1⟩ case16n18q97 (
  .showUpper 24 ⟨6,1⟩ case16n18q93 (
  .showLower 27 ⟨9,2⟩ case16n18q100 (
  .showUpper 27 ⟨9,2⟩ case16n18q258 (
  .clash case16n18q481)))))) (
  .showLower 38 ⟨6,1⟩ case16n18q96 (
  .showLower 27 ⟨10,2⟩ case16n18q100 (
  .showLower 40 ⟨5,1⟩ case16n18q114 (
  .clash case16n18q291))))) (
  .showUpper 18 ⟨0,0⟩ case16n18q1 (
  .showLower 22 ⟨8,2⟩ case16n18q1 (
  .showUpper 28 ⟨3,1⟩ case16n18q14 (
  .clash case16n18q130))))))))))))))))))))))))))))))))),
  []⟩

public theorem case16n18ok :
    case16n18data.check series5 case16n18load case16n18labels=true := by decide +kernel

public theorem case16n18no (o : series5.Valid ι F) (h : Geometry (series5.t.val ι) F) :
    ¬NodeP F (values ι case16n18load) case16n18labels :=
  StepP.reject o h case16n18ok trivial

public def case16n17q1 : SourceP := .link 19 [10,15,18,14,11,16,13,12] false
public def case16n17q3 : SourceP := .link 20 [5,15,18,6,16,7] false
public def case16n17q4 : SourceP := .link 20 [5,15,18,6,16,7] true
public def case16n17q5 : SourceP := .link 21 [3,18,14,4,13,7] false
public def case16n17q7 : SourceP := .link 22 [1,6,14,2,12] false
public def case16n17q9 : SourceP := .link 23 [0,11,16,4,13,7,2,12] false
public def case16n17q12 : SourceP := .link 24 [15,18,16] true
public def case16n17q14 : SourceP := .rule (.triangle (.old 523264) (.old 492512) .latest)
public def case16n17q20 : SourceP := .link 25 [18,14,13] false
public def case16n17q21 : SourceP := .link 25 [18,14,13] true
public def case16n17q24 : SourceP := .rule (.outside (.old 523264) (.old 287640) .latest)
public def case16n17q29 : SourceP := .link 26 [14,12] false
public def case16n17q30 : SourceP := .link 26 [14,12] true
public def case16n17q32 : SourceP := .rule (.triangle (.old 523264) (.old 152390) .latest)
public def case16n17q33 : SourceP := .rule (.outside (.old 523264) (.old 152390) .latest)
public def case16n17q39 : SourceP := .link 27 [11,16,13,12] true
public def case16n17q41 : SourceP := .rule (.triangle (.old 523264) (.old 211605) .latest)
public def case16n17q48 : SourceP := .link 28 [18,7] true
public def case16n17q50 : SourceP := .rule (.triangle (.old 492512) (.old 287640) .latest)
public def case16n17q53 : SourceP := .rule (.three (.old 492512) (.old 152390) .latest)
public def case16n17q54 : SourceP := .rule (.triangle (.old 492512) (.old 152390) .latest)
public def case16n17q58 : SourceP := .link 29 [16,7] true
public def case16n17q61 : SourceP := .rule (.triangle (.old 211605) .latest (.old 492512))
public def case16n17q65 : SourceP := .rule (.triangle (.old 152390) .latest (.old 287640))
public def case16n17q68 : SourceP := .link 30 [4,13,7] true
public def case16n17q74 : SourceP := .link 31 [2,12] true
public def case16n17q79 : SourceP := .rule (.four (.old 523264) (.old 492512) (.old 287640) .latest)
public def case16n17q80 : SourceP := .rule (.four (.old 523264) (.old 492512) (.old 152390) .latest)
public def case16n17q85 : SourceP := .rule (.four (.old 492512) (.old 287640) (.old 152390) .latest)
public def case16n17q88 : SourceP := .rule (.four (.old 287640) (.old 152390) (.old 211605) .latest)
public def case16n17q128 : SourceP := .rule (.transfer (.old 523264) (.old 287640) (.old 492512) (.old 211605) .latest .high)
public def case16n17q172 : SourceP := .rule (.incidenceEq (.old 523264) (.old 152390) (.old 287640) .latest (.old 492512) 2)
public def case16n17q250 : SourceP := .rule (.fixed (.old 492512) (.old 287640) (.old 523264) .latest (.excludeSize ⟨9,2⟩))
public def case16n17q254 : SourceP := .rule (.transfer (.old 492512) (.old 287640) (.old 523264) .latest (.old 211605) .high)
public def case16n17q267 : SourceP := .rule (.one (.old 492512) (.old 152390) .latest (.old 211605))
public def case16n17q269 : SourceP := .rule (.fixed (.old 492512) (.old 152390) (.old 523264) .latest .high)
public def case16n17q270 : SourceP := .rule (.fixed (.old 492512) (.old 152390) (.old 523264) .latest (.excludeSize ⟨9,2⟩))
public def case16n17q274 : SourceP := .rule (.transfer (.old 492512) (.old 152390) (.old 523264) .latest (.old 211605) .high)

public def case16n17load : List Ray := [⟨14,3⟩,⟨14,3⟩,⟨1,0⟩,⟨14,3⟩,⟨1,0⟩,⟨14,3⟩,⟨1,0⟩,⟨1,0⟩,⟨1,0⟩,⟨3,1⟩,⟨13,3⟩,⟨1,0⟩,⟨1,0⟩,⟨1,0⟩,⟨4,1⟩,⟨2,0⟩,⟨2,1⟩,⟨1,0⟩,⟨1,0⟩]
public def case16n17labels : List ℕ := [211605,152390,287640,492512,523264]
public def case16n17data : StepP :=
  ⟨[⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨3,1⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩],⟨0x1004000000000000209000000000000100800000000000040080000000000001380000000000000050000000000000046000000000000005800000000000000138950000000000005046000000000004609800000000000580e0000000000005fc000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001,32,109,0x12000000000000001400001a000018150000000000000b001b0000000000000009000000000000000f1f0000060c000000001600000011001e00190000001d00000a00000000080000000e0005000000001000000000000000071c0d0417000000001300030000000200010000⟩,⟨⟨0x60606060600000000000000000000000000000000000000,0x10101010100000000000000000000000000000000000000⟩,⟨0x2030302050506050a0a0a0a0a01000202040101010d000001010e010e010e0e,0x10001010101020202020200000100010000000300000000030003000303⟩⟩,
  .showUpper 21 ⟨7,1⟩ case16n17q50 (
  .showLower 6 ⟨1,0⟩ case16n17q53 (
  .showUpper 20 ⟨6,1⟩ case16n17q54 (
  .showUpper 22 ⟨6,1⟩ case16n17q54 (
  .showLower 29 ⟨2,1⟩ case16n17q61 (
  .showLower 14 ⟨3,1⟩ case16n17q65 (
  .showUpper 23 ⟨6,1⟩ case16n17q267 (
  .showLower 16 ⟨1,1⟩ case16n17q58 (
  .split 14 ⟨3,1⟩ (
  .showUpper 26 ⟨4,1⟩ case16n17q30 (
  .showUpper 21 ⟨6,1⟩ case16n17q65 (
  .showLower 28 ⟨2,0⟩ case16n17q85 (
  .showLower 30 ⟨2,0⟩ case16n17q88 (
  .showLower 25 ⟨4,1⟩ case16n17q172 (
  .showLower 19 ⟨7,2⟩ case16n17q24 (
  .showUpper 19 ⟨9,2⟩ case16n17q32 (
  .showLower 24 ⟨3,1⟩ case16n17q80 (
  .showLower 18 ⟨1,0⟩ case16n17q48 (
  .showLower 7 ⟨1,0⟩ case16n17q48 (
  .showUpper 19 ⟨8,2⟩ case16n17q270 (
  .showLower 27 ⟨3,1⟩ case16n17q274 (
  .showUpper 25 ⟨4,1⟩ case16n17q24 (
  .showUpper 13 ⟨0,0⟩ case16n17q20 (
  .showLower 4 ⟨1,0⟩ case16n17q68 (
  .showUpper 30 ⟨2,0⟩ case16n17q68 (
  .showUpper 3 ⟨0,0⟩ case16n17q5 (
  .showLower 31 ⟨2,0⟩ case16n17q88 (
  .showLower 2 ⟨1,0⟩ case16n17q74 (
  .showLower 12 ⟨1,0⟩ case16n17q74 (
  .showUpper 1 ⟨0,0⟩ case16n17q7 (
  .split 16 ⟨1,1⟩ (
  .showLower 15 ⟨1,0⟩ case16n17q12 (
  .showLower 11 ⟨1,0⟩ case16n17q39 (
  .showUpper 27 ⟨3,1⟩ case16n17q39 (
  .showLower 19 ⟨8,2⟩ case16n17q1 (
  .clash case16n17q274))))) (
  .showUpper 5 ⟨1,0⟩ case16n17q3 (
  .showUpper 0 ⟨0,0⟩ case16n17q9 (
  .showUpper 11 ⟨0,0⟩ case16n17q9 (
  .showUpper 27 ⟨3,1⟩ case16n17q39 (
  .showUpper 19 ⟨7,2⟩ case16n17q274 (
  .showUpper 10 ⟨0,0⟩ case16n17q1 (
  .showUpper 15 ⟨0,0⟩ case16n17q1 (
  .showLower 5 ⟨1,0⟩ case16n17q4 (
  .matchRow [⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨1,0⟩,⟨1,0⟩,⟨1,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨3,1⟩,⟨0,0⟩,⟨2,1⟩,⟨0,0⟩,⟨1,0⟩]))))))))))))))))))))))))))))))) (
  .showLower 26 ⟨4,1⟩ case16n17q29 (
  .showLower 19 ⟨7,2⟩ case16n17q33 (
  .showLower 24 ⟨3,1⟩ case16n17q269 (
  .showLower 27 ⟨3,1⟩ case16n17q274 (
  .split 18 ⟨0,0⟩ (
  .showLower 15 ⟨1,0⟩ case16n17q12 (
  .showUpper 24 ⟨4,1⟩ case16n17q12 (
  .showUpper 25 ⟨5,1⟩ case16n17q21 (
  .showUpper 28 ⟨1,0⟩ case16n17q48 (
  .showUpper 19 ⟨9,2⟩ case16n17q79 (
  .showUpper 19 ⟨8,2⟩ case16n17q250 (
  .showUpper 21 ⟨6,1⟩ case16n17q50 (
  .showUpper 26 ⟨4,1⟩ case16n17q33 (
  .showUpper 25 ⟨4,1⟩ case16n17q24 (
  .showUpper 12 ⟨0,0⟩ case16n17q29 (
  .showUpper 13 ⟨0,0⟩ case16n17q20 (
  .showLower 11 ⟨1,0⟩ case16n17q39 (
  .showLower 16 ⟨2,1⟩ case16n17q39 (
  .showUpper 27 ⟨3,1⟩ case16n17q39 (
  .showLower 19 ⟨8,2⟩ case16n17q1 (
  .clash case16n17q254)))))))))))))))) (
  .showLower 25 ⟨5,1⟩ case16n17q20 (
  .showLower 19 ⟨8,2⟩ case16n17q24 (
  .showLower 24 ⟨4,1⟩ case16n17q269 (
  .showLower 27 ⟨4,1⟩ case16n17q274 (
  .showLower 15 ⟨1,0⟩ case16n17q12 (
  .split 13 ⟨0,0⟩ (
  .showLower 11 ⟨1,0⟩ case16n17q39 (
  .showLower 16 ⟨2,1⟩ case16n17q39 (
  .showLower 12 ⟨1,0⟩ case16n17q39 (
  .showUpper 27 ⟨4,1⟩ case16n17q39 (
  .showLower 19 ⟨10,2⟩ case16n17q1 (
  .clash case16n17q41)))))) (
  .showLower 25 ⟨6,1⟩ case16n17q20 (
  .showLower 19 ⟨10,2⟩ case16n17q24 (
  .showLower 29 ⟨3,1⟩ case16n17q128 (
  .showLower 24 ⟨5,1⟩ case16n17q14 (
  .showLower 26 ⟨5,1⟩ case16n17q32 (
  .showLower 27 ⟨5,1⟩ case16n17q41 (
  .showLower 16 ⟨2,1⟩ case16n17q58 (
  .showLower 15 ⟨2,0⟩ case16n17q12 (
  .showLower 12 ⟨1,0⟩ case16n17q30 (
  .showLower 11 ⟨1,0⟩ case16n17q39 (
  .clash case16n17q1)))))))))))))))))))))))))))))),
  [[⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨1,0⟩,⟨1,0⟩,⟨1,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨3,1⟩,⟨0,0⟩,⟨2,1⟩,⟨0,0⟩,⟨1,0⟩]]⟩

public theorem case16n17ok :
    case16n17data.check series5 case16n17load case16n17labels=true := by decide +kernel

public theorem case16n17no (o : series5.Valid ι F) (h : Geometry (series5.t.val ι) F) :
    ¬NodeP F (values ι case16n17load) case16n17labels :=
  StepP.reject o h case16n17ok ⟨(ContinuesP.of_child (by decide +kernel) (case16n18no o h)),trivial⟩

#print axioms case16n20ok
#print axioms case16n20no
#print axioms case16n19ok
#print axioms case16n19no
#print axioms case16n18ok
#print axioms case16n18no
#print axioms case16n17ok
#print axioms case16n17no

end Nano.Pivots
