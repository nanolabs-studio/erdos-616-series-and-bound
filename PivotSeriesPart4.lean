module

public import PivotSeriesPart3
import all PivotSeriesPart3

namespace Nano.Pivots
open Finset
set_option maxRecDepth 30000
set_option maxHeartbeats 60000000
variable {α : Type} [DecidableEq α] {F : Finset (Finset α)} {ι : ℕ}

public def case16n8q3 : SourceP := .link 18 [6,16,15,7,14,8] false
public def case16n8q13 : SourceP := .link 23 [16,15,14] false
public def case16n8q14 : SourceP := .link 23 [16,15,14] true
public def case16n8q23 : SourceP := .link 24 [16,12,13] true
public def case16n8q40 : SourceP := .link 26 [12,15,14] false
public def case16n8q44 : SourceP := .rule (.outside (.old 130048) (.old 54026) .latest)
public def case16n8q49 : SourceP := .link 27 [13,14] false
public def case16n8q58 : SourceP := .link 28 [16,8] true
public def case16n8q59 : SourceP := .rule (.three (.old 115648) (.old 78640) .latest)
public def case16n8q60 : SourceP := .rule (.triangle (.old 115648) (.old 78640) .latest)
public def case16n8q64 : SourceP := .link 29 [15,7] true
public def case16n8q70 : SourceP := .link 30 [15,14,8] true
public def case16n8q73 : SourceP := .rule (.triangle (.old 54026) .latest (.old 115648))
public def case16n8q75 : SourceP := .rule (.triangle (.old 115648) .latest (.old 54026))
public def case16n8q77 : SourceP := .link 31 [7,14,8] false
public def case16n8q78 : SourceP := .link 31 [7,14,8] true
public def case16n8q88 : SourceP := .rule (.triangle (.old 43660) .latest (.old 78640))
public def case16n8q91 : SourceP := .link 32 [12,8] true
public def case16n8q106 : SourceP := .link 34 [15,3] true
public def case16n8q112 : SourceP := .link 35 [7,13,3] true
public def case16n8q120 : SourceP := .link 36 [14,8,3] false
public def case16n8q124 : SourceP := .rule (.outside (.old 54026) (.old 25001) .latest)
public def case16n8q129 : SourceP := .rule (.four (.old 130048) (.old 115648) (.old 78640) .latest)
public def case16n8q141 : SourceP := .rule (.four (.old 115648) (.old 78640) (.old 43660) .latest)
public def case16n8q142 : SourceP := .rule (.four (.old 115648) (.old 78640) (.old 54026) .latest)
public def case16n8q144 : SourceP := .rule (.four (.old 115648) (.old 43660) (.old 54026) .latest)
public def case16n8q145 : SourceP := .rule (.four (.old 115648) (.old 43660) (.old 25001) .latest)
public def case16n8q146 : SourceP := .link 38 [14,8] false
public def case16n8q155 : SourceP := .rule (.transfer (.old 130048) (.old 115648) (.old 78640) (.old 43660) .latest .high)
public def case16n8q477 : SourceP := .rule (.fixed (.old 115648) (.old 78640) (.old 130048) .latest (.excludeSize ⟨9,2⟩))
public def case16n8q569 : SourceP := .rule (.transfer (.old 115648) (.old 25001) (.old 78640) (.old 43660) .latest .high)
public def case16n8q582 : SourceP := .rule (.incidenceEq (.old 115648) (.old 25001) (.old 130048) .latest (.old 78640) 5)
public def case16n8q1143 : SourceP := .rule (.incidenceEq (.old 54026) (.old 25001) (.old 115648) .latest (.old 78640) 2)

public def case16n8load : List Ray := [⟨14,3⟩,⟨14,3⟩,⟨14,3⟩,⟨1,0⟩,⟨14,3⟩,⟨1,0⟩,⟨14,3⟩,⟨1,0⟩,⟨1,0⟩,⟨4,1⟩,⟨14,3⟩,⟨1,0⟩,⟨1,0⟩,⟨4,1⟩,⟨4,1⟩,⟨1,0⟩,⟨1,0⟩]
public def case16n8labels : List ℕ := [25001,54026,43660,78640,115648,130048]
public def case16n8data : StepP :=
  ⟨[⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨4,1⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩],⟨0x4100000000000000c000000000000000410800000000000020880000000000008008000000000000212000000000000011000000000000004180000000000000c100000000000000808000000000000101000000000000006000000000000000d000000000000000a8000000000000013000000000000001c00000000000000061a9000000000000d10a000000000000a88c0000000000013130000000000001c1c0000000000001fc0000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001,39,226,0xf001000000000000000000000000000140000000000000000000000000000002300000000000000000000000000150000000000000000001b0000000000000000001300000000000000240000000000000026161e001a00000000000000000007001d00000000000a002100000000000e002500000017000000120000001100000000000000000000000000000000001800000000000000000000001900000006000000090020000d00000000000000000000001f0000000000000000000000050008000c001c00000000000000000004000b0000000000030022000200010000⟩,⟨⟨0x606060606060000000000000000000000000000000000,0x101010101010000000000000000000000000000000000⟩,⟨0x50506050205020606020207060505060a0a0a0a0a0a0101040301010e0001010e010e010e0e0e,0x10101010001000101000002010101010202020202020000010100000300000003000300030303⟩⟩,
  .showLower 28 ⟨1,0⟩ case16n8q59 (
  .showUpper 18 ⟨7,1⟩ case16n8q60 (
  .showLower 13 ⟨3,1⟩ case16n8q88 (
  .showUpper 23 ⟨5,1⟩ case16n8q155 (
  .showUpper 31 ⟨5,1⟩ case16n8q569 (
  .split 15 ⟨0,0⟩ (
  .showUpper 29 ⟨1,0⟩ case16n8q64 (
  .showUpper 30 ⟨5,1⟩ case16n8q70 (
  .showUpper 34 ⟨1,0⟩ case16n8q106 (
  .showUpper 18 ⟨6,1⟩ case16n8q144 (
  .showLower 30 ⟨5,1⟩ case16n8q144 (
  .showLower 28 ⟨2,0⟩ case16n8q141 (
  .showUpper 38 ⟨4,1⟩ case16n8q1143 (
  .showLower 14 ⟨4,1⟩ case16n8q70 (
  .showLower 8 ⟨1,0⟩ case16n8q70 (
  .clash case16n8q146)))))))))) (
  .split 8 ⟨0,0⟩ (
  .showLower 16 ⟨1,0⟩ case16n8q58 (
  .showUpper 28 ⟨1,0⟩ case16n8q58 (
  .showUpper 32 ⟨1,0⟩ case16n8q91 (
  .showLower 30 ⟨5,1⟩ case16n8q142 (
  .showUpper 14 ⟨3,1⟩ case16n8q13 (
  .clash case16n8q70)))))) (
  .split 14 ⟨2,1⟩ (
  .showUpper 30 ⟨4,1⟩ case16n8q70 (
  .clash case16n8q73)) (
  .showLower 23 ⟨4,1⟩ case16n8q13 (
  .showLower 31 ⟨4,1⟩ case16n8q77 (
  .split 14 ⟨3,1⟩ (
  .showUpper 30 ⟨5,1⟩ case16n8q70 (
  .showUpper 18 ⟨6,1⟩ case16n8q73 (
  .showUpper 21 ⟨6,1⟩ case16n8q75 (
  .showLower 17 ⟨8,2⟩ case16n8q155 (
  .showLower 22 ⟨8,2⟩ case16n8q569 (
  .split 16 ⟨0,0⟩ (
  .showUpper 23 ⟨4,1⟩ case16n8q14 (
  .showUpper 24 ⟨4,1⟩ case16n8q23 (
  .showUpper 28 ⟨1,0⟩ case16n8q58 (
  .showUpper 17 ⟨8,2⟩ case16n8q129 (
  .showLower 24 ⟨4,1⟩ case16n8q129 (
  .showUpper 26 ⟨4,1⟩ case16n8q44 (
  .showLower 12 ⟨1,0⟩ case16n8q23 (
  .clash case16n8q40)))))))) (
  .showUpper 7 ⟨0,0⟩ case16n8q3 (
  .showUpper 29 ⟨1,0⟩ case16n8q64 (
  .showUpper 31 ⟨4,1⟩ case16n8q78 (
  .showUpper 35 ⟨4,1⟩ case16n8q112 (
  .showUpper 22 ⟨8,2⟩ case16n8q145 (
  .showLower 35 ⟨4,1⟩ case16n8q145 (
  .showUpper 36 ⟨4,1⟩ case16n8q124 (
  .showLower 3 ⟨1,0⟩ case16n8q112 (
  .clash case16n8q120))))))))))))))) (
  .showUpper 16 ⟨0,0⟩ case16n8q13 (
  .showLower 23 ⟨5,1⟩ case16n8q13 (
  .showLower 27 ⟨7,2⟩ case16n8q49 (
  .showUpper 17 ⟨9,2⟩ case16n8q582 (
  .showLower 17 ⟨9,2⟩ case16n8q155 (
  .showLower 28 ⟨2,0⟩ case16n8q477 (
  .clash case16n8q58))))))))))))))))),
  []⟩

public theorem case16n8ok :
    case16n8data.check series5 case16n8load case16n8labels=true := by decide +kernel

public theorem case16n8no (o : series5.Valid ι F) (h : Geometry (series5.t.val ι) F) :
    ¬NodeP F (values ι case16n8load) case16n8labels :=
  StepP.reject o h case16n8ok trivial

public def case16n7q1 : SourceP := .link 15 [8,14,9,11,12,10] false
public def case16n7q3 : SourceP := .link 16 [4,14,5,12,6] false
public def case16n7q5 : SourceP := .link 17 [3,14,11,10,6] false
public def case16n7q6 : SourceP := .link 17 [3,14,11,10,6] true
public def case16n7q7 : SourceP := .link 18 [1,9,5,11,2] false
public def case16n7q9 : SourceP := .link 19 [0,12,10,6,2] false
public def case16n7q21 : SourceP := .link 21 [14,11,10] true
public def case16n7q53 : SourceP := .rule (.three (.old 28912) (.old 10918) .latest)
public def case16n7q54 : SourceP := .rule (.triangle (.old 28912) (.old 10918) .latest)
public def case16n7q58 : SourceP := .link 25 [12,6] true
public def case16n7q61 : SourceP := .rule (.triangle (.old 13509) .latest (.old 28912))
public def case16n7q62 : SourceP := .rule (.triangle (.old 28912) .latest (.old 13509))
public def case16n7q68 : SourceP := .link 26 [10,6] true
public def case16n7q70 : SourceP := .rule (.triangle (.old 19656) (.old 13509) .latest)
public def case16n7q73 : SourceP := .rule (.three (.old 10918) (.old 13509) .latest)
public def case16n7q86 : SourceP := .rule (.four (.old 19656) (.old 10918) (.old 13509) .latest)
public def case16n7q331 : SourceP := .rule (.fixed (.old 19656) (.old 13509) (.old 32512) .latest .high)
public def case16n7q332 : SourceP := .rule (.fixed (.old 19656) (.old 13509) (.old 32512) .latest (.excludeSize ⟨9,2⟩))

public def case16n7load : List Ray := [⟨14,3⟩,⟨14,3⟩,⟨1,0⟩,⟨15,3⟩,⟨14,3⟩,⟨1,0⟩,⟨1,0⟩,⟨4,1⟩,⟨14,3⟩,⟨1,0⟩,⟨1,0⟩,⟨4,1⟩,⟨4,1⟩,⟨1,0⟩,⟨1,0⟩]
public def case16n7labels : List ℕ := [13509,10918,19656,28912,32512]
public def case16n7data : StepP :=
  ⟨[⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨4,1⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩],⟨0x4400000000000001040000000000000404000000000000014000000000000000a000000000000004c00000000000000500000000000000014450000000000000a260000000000004c4800000000000050700000000000005f00000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001,27,103,0x900000a00100000150b00001600140000000000000c00000000001700180000000000000600001100001a00000d0000000008000000000000000000191300000000000005000000000000070012000000000000040000000f000000030e00000200010000⟩,⟨⟨0x606060606000000000000000000000000000000,0x101010101000000000000000000000000000000⟩,⟨0x20502050506050a0a0a0a0a0100040401010e0001010e0f010e0e,0x100010101010202020202000001010000030000000303000303⟩⟩,
  .showLower 5 ⟨1,0⟩ case16n7q53 (
  .showUpper 16 ⟨6,1⟩ case16n7q54 (
  .showUpper 18 ⟨6,1⟩ case16n7q54 (
  .showLower 25 ⟨5,1⟩ case16n7q61 (
  .showUpper 19 ⟨6,1⟩ case16n7q62 (
  .showLower 2 ⟨1,0⟩ case16n7q73 (
  .showLower 12 ⟨4,1⟩ case16n7q58 (
  .showLower 6 ⟨1,0⟩ case16n7q58 (
  .showUpper 0 ⟨0,0⟩ case16n7q9 (
  .showUpper 10 ⟨0,0⟩ case16n7q9 (
  .showUpper 26 ⟨1,0⟩ case16n7q68 (
  .showUpper 4 ⟨0,0⟩ case16n7q3 (
  .showUpper 14 ⟨0,0⟩ case16n7q3 (
  .showLower 3 ⟨1,0⟩ case16n7q6 (
  .showUpper 21 ⟨4,1⟩ case16n7q21 (
  .showUpper 15 ⟨9,2⟩ case16n7q331 (
  .showUpper 15 ⟨8,2⟩ case16n7q332 (
  .showUpper 17 ⟨6,1⟩ case16n7q70 (
  .showLower 11 ⟨4,1⟩ case16n7q86 (
  .showUpper 8 ⟨0,0⟩ case16n7q1 (
  .showUpper 9 ⟨0,0⟩ case16n7q1 (
  .showUpper 3 ⟨1,0⟩ case16n7q5 (
  .showUpper 1 ⟨0,0⟩ case16n7q7 (
  .matchRow [⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨1,0⟩,⟨0,0⟩,⟨1,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨4,1⟩,⟨4,1⟩,⟨0,0⟩,⟨0,0⟩]))))))))))))))))))))))),
  [[⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨1,0⟩,⟨0,0⟩,⟨1,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨4,1⟩,⟨4,1⟩,⟨0,0⟩,⟨0,0⟩]]⟩

public theorem case16n7ok :
    case16n7data.check series5 case16n7load case16n7labels=true := by decide +kernel

public theorem case16n7no (o : series5.Valid ι F) (h : Geometry (series5.t.val ι) F) :
    ¬NodeP F (values ι case16n7load) case16n7labels :=
  StepP.reject o h case16n7ok ⟨(ContinuesP.of_child (by decide +kernel) (case16n8no o h)),trivial⟩

public def case16n6q1 : SourceP := .link 20 [12,16,14,13,18,15,17] false
public def case16n6q3 : SourceP := .link 21 [6,16,10,18,7,8,17] false
public def case16n6q7 : SourceP := .link 23 [2,10,13,18,8,15,3] false
public def case16n6q11 : SourceP := .link 25 [0,7,8,15,17,5,3] false
public def case16n6q14 : SourceP := .link 26 [16,18,17] true
public def case16n6q16 : SourceP := .rule (.triangle (.old 1044480) (.old 987072) .latest)
public def case16n6q17 : SourceP := .rule (.outside (.old 1044480) (.old 987072) .latest)
public def case16n6q22 : SourceP := .link 27 [14,15] false
public def case16n6q23 : SourceP := .link 27 [14,15] true
public def case16n6q25 : SourceP := .rule (.triangle (.old 1044480) (.old 577072) .latest)
public def case16n6q40 : SourceP := .link 29 [14,13,18,17] false
public def case16n6q44 : SourceP := .rule (.outside (.old 1044480) (.old 420394) .latest)
public def case16n6q49 : SourceP := .link 30 [15,17] false
public def case16n6q50 : SourceP := .link 30 [15,17] true
public def case16n6q57 : SourceP := .rule (.three (.old 987072) (.old 577072) .latest)
public def case16n6q58 : SourceP := .rule (.triangle (.old 987072) (.old 577072) .latest)
public def case16n6q62 : SourceP := .link 31 [10,18,8] true
public def case16n6q64 : SourceP := .rule (.triangle (.old 987072) (.old 306444) .latest)
public def case16n6q67 : SourceP := .link 32 [18,17] false
public def case16n6q68 : SourceP := .link 32 [18,17] true
public def case16n6q71 : SourceP := .rule (.triangle (.old 420394) .latest (.old 987072))
public def case16n6q72 : SourceP := .rule (.triangle (.old 987072) .latest (.old 420394))
public def case16n6q74 : SourceP := .link 33 [7,8,17] true
public def case16n6q76 : SourceP := .rule (.triangle (.old 987072) (.old 164777) .latest)
public def case16n6q82 : SourceP := .link 34 [10,15] false
public def case16n6q83 : SourceP := .link 34 [10,15] true
public def case16n6q87 : SourceP := .rule (.outside (.old 306444) .latest (.old 577072))
public def case16n6q88 : SourceP := .rule (.triangle (.old 577072) .latest (.old 306444))
public def case16n6q91 : SourceP := .link 35 [14,5] true
public def case16n6q92 : SourceP := .rule (.three (.old 577072) (.old 420394) .latest)
public def case16n6q93 : SourceP := .rule (.triangle (.old 577072) (.old 420394) .latest)
public def case16n6q96 : SourceP := .link 36 [15,5] false
public def case16n6q97 : SourceP := .link 36 [15,5] true
public def case16n6q99 : SourceP := .rule (.triangle (.old 577072) (.old 164777) .latest)
public def case16n6q100 : SourceP := .rule (.outside (.old 577072) (.old 164777) .latest)
public def case16n6q105 : SourceP := .link 37 [13,18,3] false
public def case16n6q106 : SourceP := .link 37 [13,18,3] true
public def case16n6q107 : SourceP := .rule (.three (.old 306444) (.old 420394) .latest)
public def case16n6q108 : SourceP := .rule (.triangle (.old 306444) (.old 420394) .latest)
public def case16n6q111 : SourceP := .link 38 [8,15,3] false
public def case16n6q112 : SourceP := .link 38 [8,15,3] true
public def case16n6q120 : SourceP := .link 39 [17,5,3] false
public def case16n6q121 : SourceP := .link 39 [17,5,3] true
public def case16n6q124 : SourceP := .rule (.outside (.old 420394) (.old 164777) .latest)
public def case16n6q129 : SourceP := .rule (.four (.old 1044480) (.old 987072) (.old 577072) .latest)
public def case16n6q137 : SourceP := .link 40 [13,18] true
public def case16n6q142 : SourceP := .rule (.four (.old 987072) (.old 577072) (.old 420394) .latest)
public def case16n6q143 : SourceP := .rule (.four (.old 987072) (.old 577072) (.old 164777) .latest)
public def case16n6q144 : SourceP := .rule (.four (.old 987072) (.old 306444) (.old 420394) .latest)
public def case16n6q145 : SourceP := .rule (.four (.old 987072) (.old 306444) (.old 164777) .latest)
public def case16n6q147 : SourceP := .rule (.four (.old 577072) (.old 306444) (.old 420394) .latest)
public def case16n6q150 : SourceP := .rule (.four (.old 306444) (.old 420394) (.old 164777) .latest)
public def case16n6q154 : SourceP := .rule (.transfer (.old 1044480) (.old 987072) (.old 577072) (.old 306444) .latest .high)
public def case16n6q184 : SourceP := .rule (.incidenceEq (.old 1044480) (.old 987072) (.old 420394) .latest (.old 306444) 1)
public def case16n6q185 : SourceP := .rule (.incidenceEq (.old 1044480) (.old 987072) (.old 420394) .latest (.old 306444) 3)
public def case16n6q186 : SourceP := .rule (.incidenceEq (.old 1044480) (.old 987072) (.old 420394) .latest (.old 306444) 2)
public def case16n6q187 : SourceP := .rule (.incidenceEq (.old 1044480) (.old 987072) (.old 420394) .latest (.old 306444) 5)
public def case16n6q203 : SourceP := .rule (.transfer (.old 1044480) (.old 577072) (.old 987072) (.old 420394) .latest .high)
public def case16n6q293 : SourceP := .rule (.incidence (.old 1044480) (.old 420394) (.old 987072) .latest)
public def case16n6q437 : SourceP := .rule (.fixed (.old 987072) (.old 577072) (.old 1044480) .latest (.excludeSize ⟨9,2⟩))
public def case16n6q438 : SourceP := .rule (.sumLower (.old 987072) (.old 577072) (.old 1044480) .latest)
public def case16n6q442 : SourceP := .rule (.fixed (.old 987072) (.old 577072) (.old 164777) .latest (.excludeSize ⟨9,2⟩))
public def case16n6q565 : SourceP := .rule (.incidenceEq (.old 987072) (.old 164777) (.old 420394) .latest (.old 577072) 5)
public def case16n6q663 : SourceP := .rule (.fixed (.old 577072) (.old 420394) (.old 1044480) .latest .high)
public def case16n6q666 : SourceP := .rule (.sumUpper (.old 577072) (.old 420394) (.old 1044480) .latest)
public def case16n6q699 : SourceP := .rule (.incidenceEq (.old 577072) (.old 164777) (.old 1044480) .latest (.old 987072) 2)
public def case16n6q700 : SourceP := .rule (.incidenceEq (.old 577072) (.old 164777) (.old 1044480) .latest (.old 987072) 5)
public def case16n6q829 : SourceP := .rule (.transfer (.old 306444) (.old 164777) (.old 987072) (.old 420394) .latest .high)

public def case16n6load : List Ray := [⟨14,3⟩,⟨14,3⟩,⟨14,3⟩,⟨1,0⟩,⟨14,3⟩,⟨1,0⟩,⟨13,3⟩,⟨1,0⟩,⟨1,0⟩,⟨1,0⟩,⟨1,0⟩,⟨3,1⟩,⟨14,3⟩,⟨1,0⟩,⟨1,0⟩,⟨4,1⟩,⟨1,0⟩,⟨3,1⟩,⟨1,0⟩,⟨1,0⟩]
public def case16n6labels : List ℕ := [164777,420394,306444,577072,987072,1044480]
public def case16n6data : StepP :=
  ⟨[⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨3,1⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩],⟨0x4200000000000000200280000000000008108000000000004200800000000000080200000000000004020000000000000840000000000000201800000000000060000000000000004050000000000000280000000000000066000000000000004a000000000000000c000000000000007000000000000000281a9000000000006602a000000000004a50c000000000000c43000000000000705c0000000000007f00000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001,41,167,0x1c000000000000000000000014000000000000000000110000000015250000000026000028000700001d1600171200000000000000000000000000000000190000000000200000000000000000080c000000000000000000000000130000100000002400001f060000000000220000001b0000002300000000000b000000000000000f000000050000000021000000000a0000000e270400001e0009000d03000000021a010018⟩,⟨⟨0x606060606060000000000000000000000000000000000000000,0x101010101010000000000000000000000000000000000000000⟩,⟨0x205060305020505040307060605050a0a0a0a0a0a000103010401010e00010001010d010e010e0e0e,0x1010001000101010002010101010202020202020000010001000003000000000003000300030303⟩⟩,
  .showLower 10 ⟨1,0⟩ case16n6q57 (
  .showUpper 21 ⟨6,1⟩ case16n6q58 (
  .showUpper 22 ⟨6,1⟩ case16n6q58 (
  .showLower 32 ⟨3,1⟩ case16n6q71 (
  .showUpper 24 ⟨7,1⟩ case16n6q72 (
  .showLower 35 ⟨1,0⟩ case16n6q92 (
  .showLower 37 ⟨1,0⟩ case16n6q107 (
  .showLower 17 ⟨2,1⟩ case16n6q68 (
  .split 15 ⟨3,1⟩ (
  .showUpper 27 ⟨4,1⟩ case16n6q23 (
  .showUpper 34 ⟨4,1⟩ case16n6q83 (
  .showUpper 36 ⟨4,1⟩ case16n6q97 (
  .showUpper 20 ⟨9,2⟩ case16n6q25 (
  .showUpper 23 ⟨7,1⟩ case16n6q88 (
  .showUpper 25 ⟨9,2⟩ case16n6q99 (
  .showUpper 29 ⟨5,1⟩ case16n6q44 (
  .showUpper 20 ⟨8,2⟩ case16n6q437 (
  .showUpper 25 ⟨8,2⟩ case16n6q442 (
  .showUpper 26 ⟨4,1⟩ case16n6q17 (
  .split 15 ⟨2,1⟩ (
  .showUpper 27 ⟨3,1⟩ case16n6q23 (
  .showUpper 34 ⟨3,1⟩ case16n6q83 (
  .showUpper 20 ⟨7,2⟩ case16n6q129 (
  .showLower 37 ⟨2,0⟩ case16n6q147 (
  .showUpper 26 ⟨3,1⟩ case16n6q154 (
  .showUpper 20 ⟨6,2⟩ case16n6q129 (
  .showUpper 32 ⟨3,1⟩ case16n6q293 (
  .showUpper 24 ⟨6,1⟩ case16n6q72 (
  .showLower 29 ⟨4,1⟩ case16n6q186 (
  .clash case16n6q44)))))))))) (
  .showLower 27 ⟨3,1⟩ case16n6q22 (
  .split 17 ⟨2,1⟩ (
  .showLower 18 ⟨1,0⟩ case16n6q68 (
  .showUpper 32 ⟨3,1⟩ case16n6q68 (
  .showUpper 24 ⟨6,1⟩ case16n6q72 (
  .showLower 35 ⟨2,0⟩ case16n6q142 (
  .showUpper 38 ⟨4,1⟩ case16n6q829 (
  .showUpper 29 ⟨4,1⟩ case16n6q44 (
  .showLower 14 ⟨1,0⟩ case16n6q91 (
  .showLower 5 ⟨1,0⟩ case16n6q91 (
  .showUpper 13 ⟨0,0⟩ case16n6q40 (
  .showLower 27 ⟨4,1⟩ case16n6q22 (
  .showLower 36 ⟨4,1⟩ case16n6q96 (
  .showLower 20 ⟨8,2⟩ case16n6q203 (
  .showLower 26 ⟨4,1⟩ case16n6q438 (
  .showLower 25 ⟨7,2⟩ case16n6q100 (
  .showLower 33 ⟨3,1⟩ case16n6q143 (
  .showLower 16 ⟨1,0⟩ case16n6q14 (
  .split 8 ⟨0,0⟩ (
  .showLower 7 ⟨1,0⟩ case16n6q74 (
  .showUpper 33 ⟨3,1⟩ case16n6q74 (
  .showUpper 25 ⟨7,2⟩ case16n6q143 (
  .showUpper 3 ⟨0,0⟩ case16n6q11 (
  .showUpper 37 ⟨1,0⟩ case16n6q106 (
  .showUpper 38 ⟨3,1⟩ case16n6q112 (
  .showUpper 39 ⟨3,1⟩ case16n6q121 (
  .clash case16n6q150)))))))) (
  .showUpper 7 ⟨0,0⟩ case16n6q3 (
  .showUpper 33 ⟨3,1⟩ case16n6q74 (
  .showUpper 3 ⟨0,0⟩ case16n6q111 (
  .showLower 38 ⟨4,1⟩ case16n6q111 (
  .showUpper 25 ⟨7,2⟩ case16n6q143 (
  .showUpper 37 ⟨1,0⟩ case16n6q106 (
  .showUpper 39 ⟨3,1⟩ case16n6q121 (
  .showUpper 23 ⟨6,1⟩ case16n6q150 (
  .clash case16n6q829)))))))))))))))))))))))))) (
  .split 18 ⟨0,0⟩ (
  .showUpper 32 ⟨3,1⟩ case16n6q68 (
  .showUpper 24 ⟨6,1⟩ case16n6q72 (
  .showLower 35 ⟨2,0⟩ case16n6q142 (
  .showUpper 29 ⟨4,1⟩ case16n6q44 (
  .showUpper 39 ⟨4,1⟩ case16n6q124 (
  .showLower 14 ⟨1,0⟩ case16n6q91 (
  .showLower 5 ⟨1,0⟩ case16n6q91 (
  .showUpper 13 ⟨0,0⟩ case16n6q40 (
  .showUpper 3 ⟨0,0⟩ case16n6q120 (
  .clash case16n6q106)))))))))) (
  .showLower 32 ⟨4,1⟩ case16n6q67 (
  .split 8 ⟨0,0⟩ (
  .split 3 ⟨0,0⟩ (
  .split 14 ⟨0,0⟩ (
  .showUpper 27 ⟨3,1⟩ case16n6q23 (
  .showUpper 35 ⟨1,0⟩ case16n6q91 (
  .showUpper 20 ⟨7,2⟩ case16n6q663 (
  .showUpper 29 ⟨4,1⟩ case16n6q666 (
  .showUpper 24 ⟨6,1⟩ case16n6q93 (
  .showLower 37 ⟨2,0⟩ case16n6q147 (
  .clash case16n6q186))))))) (
  .showUpper 13 ⟨0,0⟩ case16n6q1 (
  .showLower 29 ⟨5,1⟩ case16n6q40 (
  .showUpper 37 ⟨1,0⟩ case16n6q106 (
  .showLower 24 ⟨7,1⟩ case16n6q44 (
  .clash case16n6q185)))))) (
  .showLower 37 ⟨2,0⟩ case16n6q105 (
  .split 14 ⟨0,0⟩ (
  .showUpper 27 ⟨3,1⟩ case16n6q23 (
  .showUpper 35 ⟨1,0⟩ case16n6q91 (
  .showUpper 20 ⟨7,2⟩ case16n6q663 (
  .showUpper 29 ⟨4,1⟩ case16n6q666 (
  .showUpper 24 ⟨6,1⟩ case16n6q93 (
  .clash case16n6q186)))))) (
  .showUpper 13 ⟨0,0⟩ case16n6q1 (
  .showLower 29 ⟨5,1⟩ case16n6q40 (
  .showUpper 40 ⟨1,0⟩ case16n6q137 (
  .showLower 24 ⟨7,1⟩ case16n6q44 (
  .clash case16n6q187)))))))) (
  .split 3 ⟨0,0⟩ (
  .split 14 ⟨0,0⟩ (
  .showUpper 27 ⟨3,1⟩ case16n6q23 (
  .showUpper 35 ⟨1,0⟩ case16n6q91 (
  .showUpper 20 ⟨7,2⟩ case16n6q663 (
  .showUpper 29 ⟨4,1⟩ case16n6q666 (
  .showUpper 24 ⟨6,1⟩ case16n6q93 (
  .showLower 37 ⟨2,0⟩ case16n6q147 (
  .clash case16n6q186))))))) (
  .showUpper 13 ⟨0,0⟩ case16n6q1 (
  .showLower 29 ⟨5,1⟩ case16n6q40 (
  .showUpper 37 ⟨1,0⟩ case16n6q106 (
  .showLower 24 ⟨7,1⟩ case16n6q44 (
  .clash case16n6q185)))))) (
  .showUpper 13 ⟨0,0⟩ case16n6q7 (
  .showLower 23 ⟨7,1⟩ case16n6q7 (
  .showUpper 5 ⟨0,0⟩ case16n6q11 (
  .showUpper 37 ⟨2,0⟩ case16n6q106 (
  .showLower 35 ⟨2,0⟩ case16n6q147 (
  .clash case16n6q91))))))))))))))))))))))) (
  .showLower 27 ⟨4,1⟩ case16n6q22 (
  .showLower 34 ⟨5,1⟩ case16n6q82 (
  .showLower 23 ⟨7,1⟩ case16n6q87 (
  .showLower 31 ⟨2,0⟩ case16n6q64 (
  .showLower 37 ⟨2,0⟩ case16n6q108 (
  .split 17 ⟨2,1⟩ (
  .showUpper 26 ⟨4,1⟩ case16n6q14 (
  .showUpper 30 ⟨6,2⟩ case16n6q50 (
  .showUpper 32 ⟨3,1⟩ case16n6q68 (
  .showUpper 20 ⟨9,2⟩ case16n6q16 (
  .showLower 20 ⟨8,2⟩ case16n6q203 (
  .showUpper 27 ⟨4,1⟩ case16n6q203 (
  .showUpper 20 ⟨8,2⟩ case16n6q437 (
  .showLower 26 ⟨4,1⟩ case16n6q129 (
  .clash case16n6q699))))))))) (
  .showLower 30 ⟨7,2⟩ case16n6q49 (
  .showLower 39 ⟨3,1⟩ case16n6q120 (
  .split 18 ⟨0,0⟩ (
  .showLower 8 ⟨1,0⟩ case16n6q62 (
  .showUpper 31 ⟨2,0⟩ case16n6q62 (
  .showUpper 32 ⟨3,1⟩ case16n6q68 (
  .showLower 13 ⟨1,0⟩ case16n6q106 (
  .showLower 3 ⟨1,0⟩ case16n6q106 (
  .showUpper 37 ⟨2,0⟩ case16n6q106 (
  .showUpper 23 ⟨7,1⟩ case16n6q144 (
  .clash case16n6q7)))))))) (
  .showLower 32 ⟨4,1⟩ case16n6q67 (
  .showLower 29 ⟨5,1⟩ case16n6q184 (
  .split 8 ⟨0,0⟩ (
  .showUpper 31 ⟨2,0⟩ case16n6q62 (
  .showUpper 33 ⟨4,1⟩ case16n6q74 (
  .showUpper 38 ⟨5,1⟩ case16n6q112 (
  .showUpper 25 ⟨9,2⟩ case16n6q145 (
  .showUpper 25 ⟨8,2⟩ case16n6q442 (
  .showUpper 36 ⟨4,1⟩ case16n6q100 (
  .showUpper 5 ⟨0,0⟩ case16n6q96 (
  .showLower 14 ⟨1,0⟩ case16n6q91 (
  .showLower 20 ⟨9,2⟩ case16n6q1 (
  .showLower 27 ⟨5,1⟩ case16n6q22 (
  .showLower 20 ⟨10,2⟩ case16n6q437 (
  .clash case16n6q700)))))))))))) (
  .showUpper 16 ⟨0,0⟩ case16n6q3 (
  .showUpper 7 ⟨0,0⟩ case16n6q3 (
  .showUpper 33 ⟨4,1⟩ case16n6q74 (
  .showUpper 26 ⟨4,1⟩ case16n6q14 (
  .showUpper 25 ⟨9,2⟩ case16n6q76 (
  .showUpper 25 ⟨8,2⟩ case16n6q442 (
  .showUpper 20 ⟨9,2⟩ case16n6q16 (
  .showUpper 5 ⟨0,0⟩ case16n6q11 (
  .showUpper 3 ⟨0,0⟩ case16n6q11 (
  .showUpper 39 ⟨3,1⟩ case16n6q121 (
  .showUpper 24 ⟨6,1⟩ case16n6q565 (
  .showLower 20 ⟨9,2⟩ case16n6q44 (
  .clash case16n6q437))))))))))))))))))))))))))))))))),
  []⟩

public theorem case16n6ok :
    case16n6data.check series5 case16n6load case16n6labels=true := by decide +kernel

public theorem case16n6no (o : series5.Valid ι F) (h : Geometry (series5.t.val ι) F) :
    ¬NodeP F (values ι case16n6load) case16n6labels :=
  StepP.reject o h case16n6ok trivial

public def case16n5q1 : SourceP := .link 21 [11,14,17,13,16,20,15,18,12] false
public def case16n5q3 : SourceP := .link 22 [6,9,17,16,20,18,8] false
public def case16n5q5 : SourceP := .link 23 [4,14,9,13,20,15,5,8] false
public def case16n5q11 : SourceP := .link 26 [0,16,20,15,18,5,8,3,12] false
public def case16n5q13 : SourceP := .link 27 [17,16,20,18] false
public def case16n5q14 : SourceP := .link 27 [17,16,20,18] true
public def case16n5q16 : SourceP := .rule (.triangle (.old 2095104) (.old 2033600) .latest)
public def case16n5q17 : SourceP := .rule (.outside (.old 2095104) (.old 2033600) .latest)
public def case16n5q22 : SourceP := .link 28 [14,13,20,15] false
public def case16n5q23 : SourceP := .link 28 [14,13,20,15] true
public def case16n5q25 : SourceP := .rule (.triangle (.old 2095104) (.old 1107760) .latest)
public def case16n5q26 : SourceP := .rule (.outside (.old 2095104) (.old 1107760) .latest)
public def case16n5q31 : SourceP := .link 29 [14,15,12] false
public def case16n5q32 : SourceP := .link 29 [14,15,12] true
public def case16n5q34 : SourceP := .rule (.triangle (.old 2095104) (.old 579212) .latest)
public def case16n5q35 : SourceP := .rule (.outside (.old 2095104) (.old 579212) .latest)
public def case16n5q40 : SourceP := .link 30 [17,13,18,12] false
public def case16n5q41 : SourceP := .link 30 [17,13,18,12] true
public def case16n5q43 : SourceP := .rule (.triangle (.old 2095104) (.old 931114) .latest)
public def case16n5q44 : SourceP := .rule (.outside (.old 2095104) (.old 931114) .latest)
public def case16n5q50 : SourceP := .link 31 [16,20,15,18,12] true
public def case16n5q58 : SourceP := .link 32 [9,20,8] true
public def case16n5q60 : SourceP := .rule (.triangle (.old 2033600) (.old 1107760) .latest)
public def case16n5q63 : SourceP := .rule (.three (.old 2033600) (.old 579212) .latest)
public def case16n5q64 : SourceP := .rule (.triangle (.old 2033600) (.old 579212) .latest)
public def case16n5q68 : SourceP := .link 33 [17,18,8] true
public def case16n5q71 : SourceP := .rule (.triangle (.old 931114) .latest (.old 2033600))
public def case16n5q72 : SourceP := .rule (.triangle (.old 2033600) .latest (.old 931114))
public def case16n5q73 : SourceP := .link 34 [16,20,18,8] false
public def case16n5q74 : SourceP := .link 34 [16,20,18,8] true
public def case16n5q76 : SourceP := .rule (.triangle (.old 2033600) (.old 1413545) .latest)
public def case16n5q77 : SourceP := .rule (.outside (.old 2033600) (.old 1413545) .latest)
public def case16n5q83 : SourceP := .link 35 [14,9,15] true
public def case16n5q86 : SourceP := .rule (.triangle (.old 579212) .latest (.old 1107760))
public def case16n5q91 : SourceP := .link 36 [13,5,8] true
public def case16n5q92 : SourceP := .rule (.three (.old 1107760) (.old 931114) .latest)
public def case16n5q93 : SourceP := .rule (.triangle (.old 1107760) (.old 931114) .latest)
public def case16n5q96 : SourceP := .link 37 [20,15,5,8] false
public def case16n5q97 : SourceP := .link 37 [20,15,5,8] true
public def case16n5q100 : SourceP := .rule (.outside (.old 1107760) (.old 1413545) .latest)
public def case16n5q106 : SourceP := .link 38 [3,12] true
public def case16n5q107 : SourceP := .rule (.three (.old 579212) (.old 931114) .latest)
public def case16n5q108 : SourceP := .rule (.triangle (.old 579212) (.old 931114) .latest)
public def case16n5q111 : SourceP := .link 39 [15,3,12] false
public def case16n5q112 : SourceP := .link 39 [15,3,12] true
public def case16n5q114 : SourceP := .rule (.triangle (.old 579212) (.old 1413545) .latest)
public def case16n5q115 : SourceP := .rule (.outside (.old 579212) (.old 1413545) .latest)
public def case16n5q120 : SourceP := .link 40 [18,5,8,3,12] false
public def case16n5q124 : SourceP := .rule (.outside (.old 931114) (.old 1413545) .latest)
public def case16n5q130 : SourceP := .rule (.four (.old 2095104) (.old 2033600) (.old 579212) .latest)
public def case16n5q140 : SourceP := .rule (.four (.old 2095104) (.old 1107760) (.old 931114) .latest)
public def case16n5q144 : SourceP := .rule (.four (.old 2095104) (.old 579212) (.old 931114) .latest)
public def case16n5q145 : SourceP := .link 45 [15,12] false
public def case16n5q152 : SourceP := .rule (.four (.old 2033600) (.old 1107760) (.old 931114) .latest)
public def case16n5q154 : SourceP := .link 47 [20,8] true
public def case16n5q155 : SourceP := .rule (.four (.old 2033600) (.old 1107760) (.old 1413545) .latest)
public def case16n5q156 : SourceP := .rule (.four (.old 2033600) (.old 579212) (.old 931114) .latest)
public def case16n5q157 : SourceP := .rule (.four (.old 2033600) (.old 579212) (.old 1413545) .latest)
public def case16n5q161 : SourceP := .rule (.four (.old 1107760) (.old 579212) (.old 931114) .latest)
public def case16n5q170 : SourceP := .rule (.transfer (.old 2095104) (.old 2033600) (.old 1107760) (.old 579212) .latest .high)
public def case16n5q218 : SourceP := .rule (.transfer (.old 2095104) (.old 1107760) (.old 2033600) (.old 931114) .latest .high)
public def case16n5q467 : SourceP := .rule (.fixed (.old 2033600) (.old 579212) (.old 2095104) .latest .high)
public def case16n5q468 : SourceP := .rule (.fixed (.old 2033600) (.old 579212) (.old 2095104) .latest (.excludeSize ⟨9,2⟩))
public def case16n5q470 : SourceP := .rule (.sumUpper (.old 2033600) (.old 579212) (.old 2095104) .latest)
public def case16n5q472 : SourceP := .rule (.fixed (.old 2033600) (.old 579212) (.old 1413545) .latest .high)
public def case16n5q473 : SourceP := .rule (.fixed (.old 2033600) (.old 579212) (.old 1413545) .latest (.excludeSize ⟨9,2⟩))
public def case16n5q475 : SourceP := .rule (.sumUpper (.old 2033600) (.old 579212) (.old 1413545) .latest)
public def case16n5q811 : SourceP := .rule (.transfer (.old 579212) .latest (.old 2033600) (.old 931114) (.old 1413545) .high)
public def case16n5q845 : SourceP := .rule (.incidenceEq (.old 579212) .latest (.old 2095104) (.old 1413545) (.old 2033600) 2)
public def case16n5q906 : SourceP := .rule (.fixed (.old 931114) .latest (.old 1107760) (.old 579212) .high)

public def case16n5load : List Ray := [⟨14,3⟩,⟨14,3⟩,⟨14,3⟩,⟨1,0⟩,⟨14,3⟩,⟨1,0⟩,⟨14,3⟩,⟨1,0⟩,⟨1,0⟩,⟨1,0⟩,⟨3,1⟩,⟨14,3⟩,⟨1,0⟩,⟨1,0⟩,⟨1,0⟩,⟨3,1⟩,⟨1,0⟩,⟨1,0⟩,⟨2,1⟩,⟨1,0⟩,⟨1,0⟩]
public def case16n5labels : List ℕ := [1413545,931114,579212,1107760,2033600,2095104]
public def case16n5data : StepP :=
  ⟨[⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨3,1⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩],⟨0x12000000000000401000000000000100100000000000004100000000000000090000000000000108000000000000000c0000000000000150000000000000006000000000000000411280000000000009008000000000000100800000000001081200000000000002120000000000000c20000000000001501000000000000060100000000000010030000000000001590000000000000063000000000000000d000000000000010e00000000000001700000000000000159129000000000006312a000000000000d20c000000000010e3300000000000170340000000000017f800000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001,50,295,0x27000000310000002d00000000000b002900000000000026000000000000000c1c00000008000000000000000000000000000000000000211500000000000000000d00000000000024000009000000000000000000000000000000000000000000000000001700000000000012002b000000001900001e1b0000002c0000000000002500000e00000000000000282e001d00143000000000000a000000000000000000000700000000000000160000000000000000000000002f000023000000000000000000000011000000000000000000182a00000000000000131a001f000000000006000000000000000000000000000000000010000000220000000000000000000500002000000000000f0000000000000400000000000000030000000200010000⟩,⟨⟨0x60606060606000000000000000000000000000000000000000000,0x10101010101000000000000000000000000000000000000000000⟩,⟨0x2030203040404040306050206030505040308050506050a0a0a0a0a0a0100020101030101010e000101000e010e010e0e0e,0x1000101010101010101000100010101000201010101020202020202000001000001000000030000000003000300030303⟩⟩,
  .showUpper 23 ⟨8,1⟩ case16n5q60 (
  .showLower 9 ⟨1,0⟩ case16n5q63 (
  .showUpper 22 ⟨6,1⟩ case16n5q64 (
  .showUpper 24 ⟨6,1⟩ case16n5q64 (
  .showLower 33 ⟨3,1⟩ case16n5q71 (
  .showUpper 25 ⟨7,1⟩ case16n5q72 (
  .showLower 35 ⟨3,1⟩ case16n5q86 (
  .showLower 36 ⟨1,0⟩ case16n5q92 (
  .showLower 38 ⟨1,0⟩ case16n5q107 (
  .showLower 18 ⟨1,1⟩ case16n5q68 (
  .showLower 15 ⟨1,1⟩ case16n5q83 (
  .split 20 ⟨0,0⟩ (
  .showUpper 27 ⟨4,1⟩ case16n5q14 (
  .showUpper 34 ⟨4,1⟩ case16n5q74 (
  .showUpper 21 ⟨9,2⟩ case16n5q16 (
  .showUpper 26 ⟨9,2⟩ case16n5q76 (
  .showUpper 21 ⟨8,2⟩ case16n5q468 (
  .showUpper 26 ⟨8,2⟩ case16n5q473 (
  .showUpper 29 ⟨4,1⟩ case16n5q35 (
  .showUpper 39 ⟨4,1⟩ case16n5q115 (
  .split 12 ⟨0,0⟩ (
  .showLower 3 ⟨1,0⟩ case16n5q106 (
  .showUpper 38 ⟨1,0⟩ case16n5q106 (
  .showUpper 25 ⟨6,1⟩ case16n5q108 (
  .showLower 33 ⟨4,1⟩ case16n5q156 (
  .showLower 36 ⟨2,0⟩ case16n5q906 (
  .showUpper 40 ⟨4,1⟩ case16n5q124 (
  .showLower 17 ⟨1,0⟩ case16n5q68 (
  .showLower 18 ⟨2,1⟩ case16n5q68 (
  .showLower 8 ⟨1,0⟩ case16n5q68 (
  .showUpper 5 ⟨0,0⟩ case16n5q120 (
  .showLower 40 ⟨4,1⟩ case16n5q120 (
  .showLower 13 ⟨1,0⟩ case16n5q91 (
  .showLower 26 ⟨7,2⟩ case16n5q124 (
  .showLower 39 ⟨3,1⟩ case16n5q157 (
  .showLower 30 ⟨4,1⟩ case16n5q40 (
  .showLower 15 ⟨2,1⟩ case16n5q112 (
  .showLower 21 ⟨7,2⟩ case16n5q44 (
  .showLower 29 ⟨3,1⟩ case16n5q130 (
  .split 15 ⟨2,1⟩ (
  .showLower 14 ⟨1,0⟩ case16n5q32 (
  .showUpper 29 ⟨3,1⟩ case16n5q32 (
  .showUpper 21 ⟨7,2⟩ case16n5q130 (
  .showLower 27 ⟨4,1⟩ case16n5q130 (
  .showUpper 16 ⟨0,0⟩ case16n5q1 (
  .clash case16n5q14)))))) (
  .showLower 39 ⟨4,1⟩ case16n5q111 (
  .showLower 26 ⟨8,2⟩ case16n5q811 (
  .showLower 34 ⟨4,1⟩ case16n5q157 (
  .showLower 16 ⟨1,0⟩ case16n5q74 (
  .showUpper 14 ⟨0,0⟩ case16n5q1 (
  .showLower 21 ⟨8,2⟩ case16n5q1 (
  .showUpper 29 ⟨3,1⟩ case16n5q32 (
  .clash case16n5q130))))))))))))))))))))))))))) (
  .split 15 ⟨2,1⟩ (
  .showUpper 35 ⟨4,1⟩ case16n5q83 (
  .split 15 ⟨1,1⟩ (
  .showUpper 29 ⟨3,1⟩ case16n5q32 (
  .showLower 14 ⟨1,0⟩ case16n5q83 (
  .showUpper 35 ⟨3,1⟩ case16n5q83 (
  .showUpper 39 ⟨3,1⟩ case16n5q112 (
  .showUpper 21 ⟨7,2⟩ case16n5q130 (
  .showLower 36 ⟨2,0⟩ case16n5q161 (
  .showUpper 27 ⟨3,1⟩ case16n5q170 (
  .showUpper 26 ⟨7,2⟩ case16n5q157 (
  .showUpper 21 ⟨6,2⟩ case16n5q130 (
  .showUpper 40 ⟨4,1⟩ case16n5q124 (
  .split 8 ⟨0,0⟩ (
  .showLower 17 ⟨1,0⟩ case16n5q68 (
  .showLower 18 ⟨2,1⟩ case16n5q68 (
  .showLower 13 ⟨1,0⟩ case16n5q91 (
  .clash case16n5q1)))) (
  .split 18 ⟨1,1⟩ (
  .showUpper 33 ⟨3,1⟩ case16n5q68 (
  .showUpper 34 ⟨3,1⟩ case16n5q74 (
  .showUpper 25 ⟨6,1⟩ case16n5q72 (
  .showLower 38 ⟨2,0⟩ case16n5q156 (
  .showUpper 26 ⟨6,2⟩ case16n5q157 (
  .showUpper 40 ⟨3,1⟩ case16n5q124 (
  .showLower 3 ⟨1,0⟩ case16n5q106 (
  .clash case16n5q120)))))))) (
  .showUpper 5 ⟨0,0⟩ case16n5q120 (
  .showUpper 3 ⟨0,0⟩ case16n5q120 (
  .showUpper 36 ⟨2,0⟩ case16n5q91 (
  .showUpper 38 ⟨1,0⟩ case16n5q106 (
  .clash case16n5q161))))))))))))))))) (
  .showLower 29 ⟨3,1⟩ case16n5q31 (
  .showLower 45 ⟨3,1⟩ case16n5q145 (
  .showLower 31 ⟨5,2⟩ case16n5q845 (
  .split 8 ⟨0,0⟩ (
  .showUpper 32 ⟨1,0⟩ case16n5q58 (
  .showLower 18 ⟨2,1⟩ case16n5q68 (
  .showUpper 33 ⟨3,1⟩ case16n5q68 (
  .showUpper 34 ⟨3,1⟩ case16n5q74 (
  .showUpper 36 ⟨2,0⟩ case16n5q91 (
  .showUpper 37 ⟨3,1⟩ case16n5q97 (
  .showUpper 25 ⟨6,1⟩ case16n5q152 (
  .showLower 36 ⟨2,0⟩ case16n5q152 (
  .showUpper 47 ⟨0,0⟩ case16n5q154 (
  .showUpper 26 ⟨7,2⟩ case16n5q155 (
  .showLower 38 ⟨2,0⟩ case16n5q156 (
  .showUpper 40 ⟨4,1⟩ case16n5q124 (
  .showLower 5 ⟨1,0⟩ case16n5q91 (
  .showLower 3 ⟨1,0⟩ case16n5q106 (
  .clash case16n5q120))))))))))))))) (
  .split 18 ⟨1,1⟩ (
  .showUpper 27 ⟨3,1⟩ case16n5q14 (
  .showLower 16 ⟨1,0⟩ case16n5q50 (
  .showLower 17 ⟨1,0⟩ case16n5q68 (
  .showUpper 33 ⟨3,1⟩ case16n5q68 (
  .showUpper 34 ⟨3,1⟩ case16n5q74 (
  .showLower 27 ⟨3,1⟩ case16n5q13 (
  .showUpper 21 ⟨7,2⟩ case16n5q130 (
  .showLower 21 ⟨6,2⟩ case16n5q470 (
  .showLower 38 ⟨2,0⟩ case16n5q156 (
  .showUpper 26 ⟨7,2⟩ case16n5q157 (
  .showLower 3 ⟨1,0⟩ case16n5q106 (
  .showUpper 5 ⟨0,0⟩ case16n5q11 (
  .split 13 ⟨0,0⟩ (
  .showUpper 28 ⟨3,1⟩ case16n5q23 (
  .showUpper 30 ⟨3,1⟩ case16n5q41 (
  .showUpper 36 ⟨1,0⟩ case16n5q91 (
  .showUpper 21 ⟨6,2⟩ case16n5q140 (
  .showLower 28 ⟨3,1⟩ case16n5q140 (
  .showUpper 14 ⟨0,0⟩ case16n5q1 (
  .clash case16n5q23))))))) (
  .showUpper 14 ⟨0,0⟩ case16n5q1 (
  .showLower 21 ⟨7,2⟩ case16n5q1 (
  .showUpper 29 ⟨3,1⟩ case16n5q32 (
  .clash case16n5q130))))))))))))))))) (
  .split 13 ⟨0,0⟩ (
  .showUpper 28 ⟨3,1⟩ case16n5q23 (
  .showUpper 30 ⟨4,1⟩ case16n5q41 (
  .showUpper 36 ⟨2,0⟩ case16n5q91 (
  .split 14 ⟨0,0⟩ (
  .showUpper 35 ⟨3,1⟩ case16n5q83 (
  .showUpper 25 ⟨6,1⟩ case16n5q161 (
  .showLower 36 ⟨2,0⟩ case16n5q161 (
  .showLower 38 ⟨2,0⟩ case16n5q161 (
  .showUpper 40 ⟨4,1⟩ case16n5q124 (
  .showLower 5 ⟨1,0⟩ case16n5q91 (
  .showLower 3 ⟨1,0⟩ case16n5q106 (
  .clash case16n5q120)))))))) (
  .showLower 29 ⟨4,1⟩ case16n5q31 (
  .showLower 21 ⟨7,2⟩ case16n5q35 (
  .split 17 ⟨0,0⟩ (
  .showUpper 30 ⟨3,1⟩ case16n5q41 (
  .showUpper 33 ⟨3,1⟩ case16n5q68 (
  .showUpper 25 ⟨6,1⟩ case16n5q140 (
  .showLower 36 ⟨2,0⟩ case16n5q140 (
  .showLower 38 ⟨2,0⟩ case16n5q156 (
  .showUpper 40 ⟨4,1⟩ case16n5q124 (
  .showLower 5 ⟨1,0⟩ case16n5q91 (
  .showLower 3 ⟨1,0⟩ case16n5q106 (
  .clash case16n5q120))))))))) (
  .split 16 ⟨0,0⟩ (
  .showUpper 34 ⟨3,1⟩ case16n5q74 (
  .showUpper 26 ⟨7,2⟩ case16n5q157 (
  .showUpper 40 ⟨4,1⟩ case16n5q124 (
  .showUpper 5 ⟨0,0⟩ case16n5q120 (
  .showUpper 3 ⟨0,0⟩ case16n5q120 (
  .showUpper 36 ⟨1,0⟩ case16n5q91 (
  .showUpper 38 ⟨1,0⟩ case16n5q106 (
  .clash case16n5q161)))))))) (
  .showLower 21 ⟨8,2⟩ case16n5q1 (
  .showUpper 25 ⟨6,1⟩ case16n5q140 (
  .showLower 36 ⟨2,0⟩ case16n5q140 (
  .showUpper 40 ⟨4,1⟩ case16n5q124 (
  .showLower 5 ⟨1,0⟩ case16n5q91 (
  .clash case16n5q120)))))))))))))) (
  .showLower 21 ⟨6,2⟩ case16n5q1 (
  .showLower 27 ⟨3,1⟩ case16n5q467 (
  .split 14 ⟨0,0⟩ (
  .showUpper 29 ⟨3,1⟩ case16n5q32 (
  .showUpper 35 ⟨3,1⟩ case16n5q83 (
  .showUpper 21 ⟨7,2⟩ case16n5q130 (
  .showUpper 27 ⟨3,1⟩ case16n5q170 (
  .showUpper 30 ⟨4,1⟩ case16n5q44 (
  .showUpper 21 ⟨6,2⟩ case16n5q130 (
  .showUpper 17 ⟨0,0⟩ case16n5q40 (
  .showUpper 16 ⟨0,0⟩ case16n5q1 (
  .clash case16n5q14))))))))) (
  .split 17 ⟨0,0⟩ (
  .showLower 16 ⟨1,0⟩ case16n5q14 (
  .showUpper 27 ⟨3,1⟩ case16n5q14 (
  .showLower 21 ⟨8,2⟩ case16n5q1 (
  .clash case16n5q130)))) (
  .showUpper 16 ⟨0,0⟩ case16n5q1 (
  .showLower 21 ⟨8,2⟩ case16n5q1 (
  .showUpper 27 ⟨3,1⟩ case16n5q14 (
  .clash case16n5q130)))))))))))))))) (
  .showUpper 14 ⟨0,0⟩ case16n5q31 (
  .showUpper 35 ⟨4,1⟩ case16n5q83 (
  .showUpper 3 ⟨0,0⟩ case16n5q111 (
  .showLower 39 ⟨4,1⟩ case16n5q111 (
  .showLower 45 ⟨4,1⟩ case16n5q145 (
  .showLower 31 ⟨7,2⟩ case16n5q845 (
  .showUpper 38 ⟨1,0⟩ case16n5q106 (
  .showLower 26 ⟨8,2⟩ case16n5q811 (
  .showLower 34 ⟨4,1⟩ case16n5q472 (
  .showLower 16 ⟨1,0⟩ case16n5q50 (
  .showLower 18 ⟨2,1⟩ case16n5q50 (
  .showLower 33 ⟨4,1⟩ case16n5q156 (
  .showLower 36 ⟨2,0⟩ case16n5q161 (
  .showLower 8 ⟨1,0⟩ case16n5q74 (
  .showLower 17 ⟨1,0⟩ case16n5q68 (
  .showUpper 5 ⟨0,0⟩ case16n5q11 (
  .showUpper 13 ⟨0,0⟩ case16n5q1 (
  .clash case16n5q91)))))))))))))))))))))))))))) (
  .split 12 ⟨0,0⟩ (
  .showUpper 29 ⟨4,1⟩ case16n5q32 (
  .showUpper 30 ⟨4,1⟩ case16n5q41 (
  .showLower 3 ⟨1,0⟩ case16n5q106 (
  .showUpper 38 ⟨1,0⟩ case16n5q106 (
  .showUpper 39 ⟨4,1⟩ case16n5q112 (
  .showUpper 21 ⟨9,2⟩ case16n5q144 (
  .showUpper 25 ⟨6,1⟩ case16n5q108 (
  .showLower 33 ⟨4,1⟩ case16n5q156 (
  .showLower 36 ⟨2,0⟩ case16n5q906 (
  .showUpper 26 ⟨9,2⟩ case16n5q114 (
  .showUpper 21 ⟨8,2⟩ case16n5q468 (
  .showLower 17 ⟨1,0⟩ case16n5q68 (
  .showLower 18 ⟨2,1⟩ case16n5q68 (
  .showLower 8 ⟨1,0⟩ case16n5q68 (
  .showUpper 26 ⟨8,2⟩ case16n5q473 (
  .showUpper 27 ⟨4,1⟩ case16n5q17 (
  .showUpper 16 ⟨0,0⟩ case16n5q3 (
  .showLower 27 ⟨4,1⟩ case16n5q13 (
  .showUpper 34 ⟨4,1⟩ case16n5q74 (
  .showLower 40 ⟨4,1⟩ case16n5q120 (
  .showLower 26 ⟨7,2⟩ case16n5q124 (
  .showUpper 40 ⟨4,1⟩ case16n5q124 (
  .showLower 39 ⟨3,1⟩ case16n5q157 (
  .showLower 21 ⟨7,2⟩ case16n5q17 (
  .showLower 29 ⟨3,1⟩ case16n5q130 (
  .showUpper 5 ⟨0,0⟩ case16n5q120 (
  .showLower 15 ⟨2,1⟩ case16n5q112 (
  .showLower 13 ⟨1,0⟩ case16n5q91 (
  .split 15 ⟨2,1⟩ (
  .showLower 14 ⟨1,0⟩ case16n5q32 (
  .showUpper 29 ⟨3,1⟩ case16n5q32 (
  .showLower 21 ⟨8,2⟩ case16n5q1 (
  .clash case16n5q130)))) (
  .showUpper 14 ⟨0,0⟩ case16n5q1 (
  .showLower 21 ⟨8,2⟩ case16n5q1 (
  .showUpper 29 ⟨3,1⟩ case16n5q32 (
  .clash case16n5q130))))))))))))))))))))))))))))))))) (
  .split 15 ⟨2,1⟩ (
  .showUpper 29 ⟨4,1⟩ case16n5q32 (
  .showUpper 35 ⟨4,1⟩ case16n5q83 (
  .showUpper 39 ⟨4,1⟩ case16n5q112 (
  .showUpper 21 ⟨9,2⟩ case16n5q34 (
  .showUpper 23 ⟨7,1⟩ case16n5q86 (
  .showUpper 26 ⟨9,2⟩ case16n5q114 (
  .showUpper 21 ⟨8,2⟩ case16n5q468 (
  .showUpper 26 ⟨8,2⟩ case16n5q473 (
  .showUpper 27 ⟨4,1⟩ case16n5q17 (
  .showUpper 34 ⟨4,1⟩ case16n5q77 (
  .split 15 ⟨1,1⟩ (
  .showUpper 29 ⟨3,1⟩ case16n5q32 (
  .showLower 14 ⟨1,0⟩ case16n5q83 (
  .showUpper 35 ⟨3,1⟩ case16n5q83 (
  .showUpper 39 ⟨3,1⟩ case16n5q112 (
  .showUpper 21 ⟨7,2⟩ case16n5q130 (
  .showUpper 23 ⟨6,1⟩ case16n5q86 (
  .showLower 36 ⟨2,0⟩ case16n5q161 (
  .showUpper 27 ⟨3,1⟩ case16n5q170 (
  .showUpper 26 ⟨7,2⟩ case16n5q157 (
  .showUpper 21 ⟨6,2⟩ case16n5q130 (
  .showUpper 40 ⟨4,1⟩ case16n5q124 (
  .showUpper 28 ⟨3,1⟩ case16n5q26 (
  .showUpper 13 ⟨0,0⟩ case16n5q22 (
  .showLower 5 ⟨1,0⟩ case16n5q91 (
  .showLower 8 ⟨1,0⟩ case16n5q91 (
  .showUpper 36 ⟨2,0⟩ case16n5q91 (
  .showUpper 3 ⟨0,0⟩ case16n5q120 (
  .showLower 38 ⟨2,0⟩ case16n5q161 (
  .clash case16n5q106))))))))))))))))))) (
  .split 8 ⟨0,0⟩ (
  .showLower 17 ⟨1,0⟩ case16n5q68 (
  .showLower 18 ⟨2,1⟩ case16n5q68 (
  .showUpper 33 ⟨3,1⟩ case16n5q68 (
  .showUpper 25 ⟨6,1⟩ case16n5q72 (
  .showLower 38 ⟨2,0⟩ case16n5q156 (
  .showUpper 40 ⟨4,1⟩ case16n5q124 (
  .showUpper 30 ⟨4,1⟩ case16n5q44 (
  .showLower 3 ⟨1,0⟩ case16n5q106 (
  .showUpper 5 ⟨0,0⟩ case16n5q120 (
  .showUpper 13 ⟨0,0⟩ case16n5q40 (
  .clash case16n5q91))))))))))) (
  .split 18 ⟨1,1⟩ (
  .showLower 17 ⟨1,0⟩ case16n5q68 (
  .showUpper 33 ⟨3,1⟩ case16n5q68 (
  .showUpper 25 ⟨6,1⟩ case16n5q72 (
  .showLower 38 ⟨2,0⟩ case16n5q156 (
  .showUpper 28 ⟨4,1⟩ case16n5q218 (
  .showUpper 40 ⟨4,1⟩ case16n5q124 (
  .showLower 3 ⟨1,0⟩ case16n5q106 (
  .showUpper 5 ⟨0,0⟩ case16n5q120 (
  .split 13 ⟨0,0⟩ (
  .showUpper 30 ⟨3,1⟩ case16n5q41 (
  .showUpper 36 ⟨1,0⟩ case16n5q91 (
  .showUpper 21 ⟨7,2⟩ case16n5q140 (
  .showUpper 23 ⟨6,1⟩ case16n5q93 (
  .showLower 35 ⟨4,1⟩ case16n5q161 (
  .showUpper 28 ⟨3,1⟩ case16n5q218 (
  .showLower 14 ⟨1,0⟩ case16n5q83 (
  .clash case16n5q22)))))))) (
  .showLower 21 ⟨7,2⟩ case16n5q1 (
  .showUpper 14 ⟨0,0⟩ case16n5q22 (
  .showUpper 29 ⟨3,1⟩ case16n5q32 (
  .showUpper 35 ⟨3,1⟩ case16n5q83 (
  .showUpper 21 ⟨7,2⟩ case16n5q130 (
  .showLower 27 ⟨4,1⟩ case16n5q130 (
  .clash case16n5q170)))))))))))))))) (
  .showUpper 16 ⟨0,0⟩ case16n5q73 (
  .split 13 ⟨0,0⟩ (
  .showUpper 36 ⟨2,0⟩ case16n5q91 (
  .split 14 ⟨0,0⟩ (
  .showUpper 35 ⟨3,1⟩ case16n5q83 (
  .showUpper 23 ⟨6,1⟩ case16n5q86 (
  .showLower 36 ⟨2,0⟩ case16n5q161 (
  .showUpper 37 ⟨4,1⟩ case16n5q100 (
  .showLower 5 ⟨1,0⟩ case16n5q91 (
  .clash case16n5q96)))))) (
  .showLower 28 ⟨4,1⟩ case16n5q22 (
  .split 17 ⟨0,0⟩ (
  .showUpper 27 ⟨3,1⟩ case16n5q14 (
  .showUpper 33 ⟨3,1⟩ case16n5q68 (
  .showUpper 21 ⟨7,2⟩ case16n5q130 (
  .showUpper 25 ⟨6,1⟩ case16n5q72 (
  .showLower 38 ⟨2,0⟩ case16n5q156 (
  .showLower 23 ⟨7,1⟩ case16n5q218 (
  .showLower 36 ⟨2,0⟩ case16n5q93 (
  .showUpper 40 ⟨4,1⟩ case16n5q124 (
  .showLower 3 ⟨1,0⟩ case16n5q106 (
  .showLower 5 ⟨1,0⟩ case16n5q91 (
  .clash case16n5q120))))))))))) (
  .split 5 ⟨0,0⟩ (
  .showUpper 36 ⟨1,0⟩ case16n5q91 (
  .showUpper 25 ⟨6,1⟩ case16n5q93 (
  .showLower 38 ⟨2,0⟩ case16n5q161 (
  .showUpper 40 ⟨4,1⟩ case16n5q124 (
  .showLower 3 ⟨1,0⟩ case16n5q106 (
  .clash case16n5q120)))))) (
  .showLower 23 ⟨7,1⟩ case16n5q5 (
  .showUpper 3 ⟨0,0⟩ case16n5q11 (
  .showLower 38 ⟨2,0⟩ case16n5q161 (
  .clash case16n5q106))))))))) (
  .showLower 21 ⟨7,2⟩ case16n5q1 (
  .split 14 ⟨0,0⟩ (
  .showUpper 29 ⟨3,1⟩ case16n5q32 (
  .showUpper 35 ⟨3,1⟩ case16n5q83 (
  .showUpper 21 ⟨7,2⟩ case16n5q130 (
  .showLower 27 ⟨4,1⟩ case16n5q130 (
  .clash case16n5q170))))) (
  .showUpper 17 ⟨0,0⟩ case16n5q1 (
  .showLower 21 ⟨8,2⟩ case16n5q1 (
  .showUpper 27 ⟨3,1⟩ case16n5q14 (
  .clash case16n5q130))))))))))))))))))))) (
  .showLower 28 ⟨4,1⟩ case16n5q22 (
  .showLower 45 ⟨4,1⟩ case16n5q145 (
  .showLower 31 ⟨7,2⟩ case16n5q845 (
  .split 8 ⟨0,0⟩ (
  .showLower 18 ⟨2,1⟩ case16n5q68 (
  .showUpper 33 ⟨3,1⟩ case16n5q68 (
  .showUpper 34 ⟨4,1⟩ case16n5q74 (
  .showLower 38 ⟨2,0⟩ case16n5q156 (
  .showUpper 26 ⟨9,2⟩ case16n5q76 (
  .showLower 3 ⟨1,0⟩ case16n5q106 (
  .showLower 26 ⟨8,2⟩ case16n5q11 (
  .showUpper 26 ⟨8,2⟩ case16n5q473 (
  .showLower 39 ⟨5,1⟩ case16n5q111 (
  .showLower 34 ⟨4,1⟩ case16n5q472 (
  .clash case16n5q475))))))))))) (
  .showLower 37 ⟨5,1⟩ case16n5q96 (
  .split 18 ⟨1,1⟩ (
  .showLower 16 ⟨1,0⟩ case16n5q50 (
  .showUpper 33 ⟨3,1⟩ case16n5q68 (
  .showUpper 34 ⟨4,1⟩ case16n5q74 (
  .showLower 38 ⟨2,0⟩ case16n5q156 (
  .showUpper 26 ⟨9,2⟩ case16n5q76 (
  .showUpper 26 ⟨8,2⟩ case16n5q473 (
  .showLower 3 ⟨1,0⟩ case16n5q106 (
  .clash case16n5q11)))))))) (
  .split 13 ⟨0,0⟩ (
  .showUpper 30 ⟨4,1⟩ case16n5q41 (
  .showUpper 36 ⟨2,0⟩ case16n5q91 (
  .showUpper 21 ⟨9,2⟩ case16n5q43 (
  .showUpper 23 ⟨7,1⟩ case16n5q93 (
  .showUpper 21 ⟨8,2⟩ case16n5q468 (
  .showUpper 29 ⟨4,1⟩ case16n5q35 (
  .showUpper 14 ⟨0,0⟩ case16n5q31 (
  .showUpper 28 ⟨4,1⟩ case16n5q23 (
  .split 17 ⟨0,0⟩ (
  .showUpper 30 ⟨3,1⟩ case16n5q41 (
  .showUpper 33 ⟨3,1⟩ case16n5q68 (
  .showUpper 25 ⟨6,1⟩ case16n5q72 (
  .showLower 38 ⟨2,0⟩ case16n5q156 (
  .showUpper 40 ⟨5,1⟩ case16n5q124 (
  .showLower 3 ⟨1,0⟩ case16n5q106 (
  .showUpper 5 ⟨0,0⟩ case16n5q120 (
  .showUpper 36 ⟨1,0⟩ case16n5q91 (
  .showUpper 23 ⟨6,1⟩ case16n5q93 (
  .showUpper 21 ⟨7,2⟩ case16n5q140 (
  .clash case16n5q218))))))))))) (
  .showUpper 16 ⟨0,0⟩ case16n5q1 (
  .showUpper 34 ⟨4,1⟩ case16n5q74 (
  .showUpper 26 ⟨9,2⟩ case16n5q76 (
  .showUpper 37 ⟨5,1⟩ case16n5q100 (
  .showUpper 26 ⟨8,2⟩ case16n5q473 (
  .showUpper 5 ⟨0,0⟩ case16n5q96 (
  .showLower 23 ⟨7,1⟩ case16n5q100 (
  .showUpper 36 ⟨1,0⟩ case16n5q91 (
  .clash case16n5q93)))))))))))))))))) (
  .showLower 23 ⟨7,1⟩ case16n5q5 (
  .showLower 28 ⟨5,1⟩ case16n5q22 (
  .split 14 ⟨0,0⟩ (
  .showUpper 28 ⟨5,1⟩ case16n5q23 (
  .showUpper 35 ⟨4,1⟩ case16n5q83 (
  .showUpper 21 ⟨9,2⟩ case16n5q25 (
  .showUpper 23 ⟨7,1⟩ case16n5q86 (
  .showUpper 21 ⟨8,2⟩ case16n5q468 (
  .showLower 33 ⟨4,1⟩ case16n5q218 (
  .showUpper 17 ⟨0,0⟩ case16n5q1 (
  .clash case16n5q68)))))))) (
  .showUpper 5 ⟨0,0⟩ case16n5q5 (
  .showLower 23 ⟨8,1⟩ case16n5q5 (
  .showUpper 36 ⟨2,0⟩ case16n5q91 (
  .clash case16n5q93))))))))))))))))))))))))))),
  []⟩

public theorem case16n5ok :
    case16n5data.check series5 case16n5load case16n5labels=true := by decide +kernel

public theorem case16n5no (o : series5.Valid ι F) (h : Geometry (series5.t.val ι) F) :
    ¬NodeP F (values ι case16n5load) case16n5labels :=
  StepP.reject o h case16n5ok trivial

#print axioms case16n8ok
#print axioms case16n8no
#print axioms case16n7ok
#print axioms case16n7no
#print axioms case16n6ok
#print axioms case16n6no
#print axioms case16n5ok
#print axioms case16n5no

end Nano.Pivots
