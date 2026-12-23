module

public import PivotSeriesPart2
import all PivotSeriesPart2

namespace Nano.Pivots
open Finset
set_option maxRecDepth 30000
set_option maxHeartbeats 60000000
variable {α : Type} [DecidableEq α] {F : Finset (Finset α)} {ι : ℕ}

public def case16n16q1 : SourceP := .link 19 [10,13,15,11,17,16] false
public def case16n16q3 : SourceP := .link 20 [6,15,9,8,7,17,16] false
public def case16n16q7 : SourceP := .link 22 [2,13,11,9,7,17,3] false
public def case16n16q9 : SourceP := .link 23 [1,15,11,9,16,5,3] false
public def case16n16q13 : SourceP := .link 25 [15,17,16] false
public def case16n16q14 : SourceP := .link 25 [15,17,16] true
public def case16n16q16 : SourceP := .rule (.triangle (.old 523264) (.old 492480) .latest)
public def case16n16q17 : SourceP := .rule (.outside (.old 523264) (.old 492480) .latest)
public def case16n16q22 : SourceP := .rule (.three (.old 523264) (.old 291632) .latest)
public def case16n16q23 : SourceP := .rule (.triangle (.old 523264) (.old 291632) .latest)
public def case16n16q27 : SourceP := .link 26 [13,11,17] true
public def case16n16q29 : SourceP := .rule (.triangle (.old 523264) (.old 158348) .latest)
public def case16n16q33 : SourceP := .link 27 [15,11,16] true
public def case16n16q35 : SourceP := .rule (.triangle (.old 523264) (.old 105002) .latest)
public def case16n16q41 : SourceP := .link 28 [17,16] false
public def case16n16q42 : SourceP := .link 28 [17,16] true
public def case16n16q45 : SourceP := .rule (.triangle (.old 217513) .latest (.old 523264))
public def case16n16q46 : SourceP := .rule (.triangle (.old 523264) .latest (.old 217513))
public def case16n16q47 : SourceP := .link 29 [9,8] false
public def case16n16q48 : SourceP := .link 29 [9,8] true
public def case16n16q50 : SourceP := .rule (.triangle (.old 492480) (.old 291632) .latest)
public def case16n16q56 : SourceP := .link 30 [9,7,17] false
public def case16n16q60 : SourceP := .rule (.outside (.old 492480) (.old 158348) .latest)
public def case16n16q73 : SourceP := .link 32 [8,7,17,16] false
public def case16n16q77 : SourceP := .rule (.outside (.old 492480) (.old 217513) .latest)
public def case16n16q82 : SourceP := .link 33 [13,9] false
public def case16n16q83 : SourceP := .link 33 [13,9] true
public def case16n16q87 : SourceP := .rule (.outside (.old 158348) .latest (.old 291632))
public def case16n16q88 : SourceP := .rule (.triangle (.old 291632) .latest (.old 158348))
public def case16n16q90 : SourceP := .link 34 [9,5] false
public def case16n16q91 : SourceP := .link 34 [9,5] true
public def case16n16q93 : SourceP := .rule (.triangle (.old 291632) (.old 105002) .latest)
public def case16n16q94 : SourceP := .rule (.outside (.old 291632) (.old 105002) .latest)
public def case16n16q100 : SourceP := .link 35 [8,5] true
public def case16n16q101 : SourceP := .rule (.three (.old 291632) (.old 217513) .latest)
public def case16n16q102 : SourceP := .rule (.triangle (.old 291632) (.old 217513) .latest)
public def case16n16q106 : SourceP := .link 36 [11,9,3] true
public def case16n16q115 : SourceP := .link 37 [7,17,3] true
public def case16n16q116 : SourceP := .rule (.three (.old 158348) (.old 217513) .latest)
public def case16n16q117 : SourceP := .rule (.triangle (.old 158348) (.old 217513) .latest)
public def case16n16q120 : SourceP := .link 38 [16,5,3] false
public def case16n16q121 : SourceP := .link 38 [16,5,3] true
public def case16n16q124 : SourceP := .rule (.outside (.old 105002) (.old 217513) .latest)
public def case16n16q129 : SourceP := .rule (.four (.old 523264) (.old 492480) (.old 291632) .latest)
public def case16n16q136 : SourceP := .rule (.four (.old 523264) (.old 291632) (.old 105002) .latest)
public def case16n16q137 : SourceP := .rule (.four (.old 523264) (.old 291632) (.old 217513) .latest)
public def case16n16q138 : SourceP := .rule (.four (.old 523264) (.old 158348) (.old 105002) .latest)
public def case16n16q139 : SourceP := .rule (.four (.old 523264) (.old 158348) (.old 217513) .latest)
public def case16n16q150 : SourceP := .rule (.four (.old 291632) (.old 158348) (.old 217513) .latest)
public def case16n16q151 : SourceP := .rule (.four (.old 291632) (.old 105002) (.old 217513) .latest)
public def case16n16q152 : SourceP := .rule (.four (.old 158348) (.old 105002) (.old 217513) .latest)
public def case16n16q156 : SourceP := .rule (.transfer (.old 523264) (.old 492480) (.old 291632) (.old 158348) .latest .high)
public def case16n16q192 : SourceP := .rule (.incidenceEq (.old 523264) (.old 492480) (.old 217513) .latest (.old 291632) 2)
public def case16n16q195 : SourceP := .rule (.incidenceEq (.old 523264) (.old 492480) (.old 217513) .latest (.old 158348) 1)
public def case16n16q196 : SourceP := .rule (.incidenceEq (.old 523264) (.old 492480) (.old 217513) .latest (.old 158348) 3)
public def case16n16q197 : SourceP := .rule (.incidenceEq (.old 523264) (.old 492480) (.old 217513) .latest (.old 158348) 2)
public def case16n16q202 : SourceP := .rule (.fixed (.old 523264) (.old 291632) (.old 492480) .latest (.excludeSize ⟨9,2⟩))
public def case16n16q203 : SourceP := .rule (.sumLower (.old 523264) (.old 291632) (.old 492480) .latest)
public def case16n16q207 : SourceP := .rule (.fixed (.old 523264) (.old 291632) (.old 105002) .latest (.excludeSize ⟨9,2⟩))
public def case16n16q330 : SourceP := .rule (.incidenceEq (.old 523264) (.old 105002) (.old 217513) .latest (.old 291632) 5)
public def case16n16q428 : SourceP := .rule (.transfer (.old 492480) (.old 291632) (.old 523264) (.old 217513) .latest .high)
public def case16n16q513 : SourceP := .rule (.incidence (.old 492480) (.old 217513) (.old 523264) .latest)
public def case16n16q684 : SourceP := .rule (.fixed (.old 291632) (.old 217513) (.old 492480) .latest .high)
public def case16n16q687 : SourceP := .rule (.sumUpper (.old 291632) (.old 217513) (.old 492480) .latest)
public def case16n16q791 : SourceP := .rule (.transfer (.old 158348) (.old 105002) (.old 523264) (.old 217513) .latest .high)

public def case16n16load : List Ray := [⟨14,3⟩,⟨14,3⟩,⟨14,3⟩,⟨1,0⟩,⟨14,3⟩,⟨1,0⟩,⟨14,3⟩,⟨1,0⟩,⟨1,0⟩,⟨4,1⟩,⟨14,3⟩,⟨1,0⟩,⟨1,0⟩,⟨1,0⟩,⟨3,1⟩,⟨1,0⟩,⟨3,1⟩,⟨1,0⟩,⟨1,0⟩]
public def case16n16labels : List ℕ := [217513,105002,158348,291632,492480,523264]
public def case16n16data : StepP :=
  ⟨[⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨3,1⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩],⟨0x200800000000000018000000000000001002800000000000200880000000000000a080000000000000120000000000000022000000000000022000000000000030180000000000001820000000000000202800000000000000300000000000003000000000000000188000000000000022800000000000003800000000000000301a90000000000018a2a0000000000022a8c000000000000233000000000000383c0000000000003ac000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001,41,221,0x1e000000000000000000000000000000000019000000000000130000000000000000000000270000000000000000000000150000000000000026000000002500000000000000280000000000000a1c00240000000000001700070000000000180010000c0000000000000000000000001d00002200000000000000001a00000000000000210000162000000000000000000000090000230000060000000f0b000000001400000000000000000000000000000012000008000005000e1f000000000000000000111b00040d000000000000030000000200010000⟩,⟨⟨0x6060606060600000000000000000000000000000000000000,0x1010101010100000000000000000000000000000000000000⟩,⟨0x20405030602050506080605040503050a0a0a0a0a0a00010301000100010e0401010e010e010e0e0e,0x1010001000101010201010101000102020202020200000100000000000301000003000300030303⟩⟩,
  .showLower 13 ⟨1,0⟩ case16n16q22 (
  .showUpper 19 ⟨6,1⟩ case16n16q23 (
  .showUpper 21 ⟨6,1⟩ case16n16q23 (
  .showLower 28 ⟨3,1⟩ case16n16q45 (
  .showUpper 24 ⟨7,1⟩ case16n16q46 (
  .showLower 35 ⟨1,0⟩ case16n16q101 (
  .showLower 37 ⟨1,0⟩ case16n16q116 (
  .showLower 16 ⟨2,1⟩ case16n16q42 (
  .split 9 ⟨3,1⟩ (
  .showUpper 29 ⟨4,1⟩ case16n16q48 (
  .showUpper 33 ⟨4,1⟩ case16n16q83 (
  .showUpper 34 ⟨4,1⟩ case16n16q91 (
  .showUpper 20 ⟨9,2⟩ case16n16q50 (
  .showUpper 22 ⟨7,1⟩ case16n16q88 (
  .showUpper 23 ⟨9,2⟩ case16n16q93 (
  .showUpper 32 ⟨5,1⟩ case16n16q77 (
  .showUpper 20 ⟨8,2⟩ case16n16q202 (
  .showUpper 23 ⟨8,2⟩ case16n16q207 (
  .showUpper 25 ⟨4,1⟩ case16n16q17 (
  .split 9 ⟨2,1⟩ (
  .showUpper 29 ⟨3,1⟩ case16n16q48 (
  .showUpper 33 ⟨3,1⟩ case16n16q83 (
  .showUpper 20 ⟨7,2⟩ case16n16q129 (
  .showLower 37 ⟨2,0⟩ case16n16q150 (
  .showUpper 25 ⟨3,1⟩ case16n16q156 (
  .showUpper 20 ⟨6,2⟩ case16n16q129 (
  .showUpper 28 ⟨3,1⟩ case16n16q513 (
  .showUpper 24 ⟨6,1⟩ case16n16q46 (
  .showLower 32 ⟨4,1⟩ case16n16q197 (
  .clash case16n16q77)))))))))) (
  .showLower 29 ⟨3,1⟩ case16n16q47 (
  .split 16 ⟨2,1⟩ (
  .showLower 17 ⟨1,0⟩ case16n16q42 (
  .showUpper 28 ⟨3,1⟩ case16n16q42 (
  .showUpper 24 ⟨6,1⟩ case16n16q46 (
  .showLower 35 ⟨2,0⟩ case16n16q137 (
  .showUpper 36 ⟨4,1⟩ case16n16q791 (
  .showUpper 32 ⟨4,1⟩ case16n16q77 (
  .showLower 8 ⟨1,0⟩ case16n16q100 (
  .showLower 5 ⟨1,0⟩ case16n16q100 (
  .showUpper 7 ⟨0,0⟩ case16n16q73 (
  .showLower 29 ⟨4,1⟩ case16n16q47 (
  .showLower 34 ⟨4,1⟩ case16n16q90 (
  .showLower 20 ⟨8,2⟩ case16n16q428 (
  .showLower 23 ⟨7,2⟩ case16n16q94 (
  .showLower 25 ⟨4,1⟩ case16n16q129 (
  .showLower 15 ⟨1,0⟩ case16n16q14 (
  .split 11 ⟨0,0⟩ (
  .showUpper 27 ⟨3,1⟩ case16n16q33 (
  .showUpper 23 ⟨7,2⟩ case16n16q136 (
  .showUpper 3 ⟨0,0⟩ case16n16q9 (
  .showUpper 36 ⟨3,1⟩ case16n16q106 (
  .showUpper 37 ⟨1,0⟩ case16n16q115 (
  .showUpper 38 ⟨3,1⟩ case16n16q121 (
  .clash case16n16q152))))))) (
  .showUpper 3 ⟨0,0⟩ case16n16q9 (
  .showLower 23 ⟨8,2⟩ case16n16q9 (
  .showUpper 37 ⟨1,0⟩ case16n16q115 (
  .showUpper 38 ⟨3,1⟩ case16n16q121 (
  .clash case16n16q152))))))))))))))))))))) (
  .showLower 38 ⟨3,1⟩ case16n16q120 (
  .split 17 ⟨0,0⟩ (
  .showUpper 28 ⟨3,1⟩ case16n16q42 (
  .showUpper 24 ⟨6,1⟩ case16n16q46 (
  .showLower 35 ⟨2,0⟩ case16n16q137 (
  .showUpper 32 ⟨4,1⟩ case16n16q77 (
  .showUpper 38 ⟨4,1⟩ case16n16q124 (
  .showLower 8 ⟨1,0⟩ case16n16q100 (
  .showLower 5 ⟨1,0⟩ case16n16q100 (
  .showUpper 7 ⟨0,0⟩ case16n16q73 (
  .showUpper 3 ⟨0,0⟩ case16n16q120 (
  .clash case16n16q115)))))))))) (
  .showUpper 15 ⟨0,0⟩ case16n16q13 (
  .showLower 28 ⟨4,1⟩ case16n16q41 (
  .split 11 ⟨0,0⟩ (
  .showUpper 26 ⟨2,0⟩ case16n16q27 (
  .showUpper 27 ⟨3,1⟩ case16n16q33 (
  .showUpper 23 ⟨7,2⟩ case16n16q136 (
  .split 3 ⟨0,0⟩ (
  .showUpper 36 ⟨3,1⟩ case16n16q106 (
  .split 5 ⟨0,0⟩ (
  .showLower 8 ⟨1,0⟩ case16n16q100 (
  .showUpper 38 ⟨3,1⟩ case16n16q121 (
  .showUpper 24 ⟨6,1⟩ case16n16q330 (
  .showLower 32 ⟨5,1⟩ case16n16q73 (
  .clash case16n16q77))))) (
  .showLower 23 ⟨7,2⟩ case16n16q9 (
  .showUpper 22 ⟨6,1⟩ case16n16q138 (
  .showUpper 30 ⟨4,1⟩ case16n16q60 (
  .showUpper 7 ⟨0,0⟩ case16n16q56 (
  .showUpper 37 ⟨1,0⟩ case16n16q115 (
  .showUpper 24 ⟨6,1⟩ case16n16q117 (
  .showLower 35 ⟨2,0⟩ case16n16q150 (
  .showUpper 32 ⟨4,1⟩ case16n16q77 (
  .clash case16n16q192))))))))))) (
  .showUpper 5 ⟨0,0⟩ case16n16q9 (
  .showLower 23 ⟨7,2⟩ case16n16q9 (
  .showUpper 34 ⟨3,1⟩ case16n16q91 (
  .clash case16n16q136)))))))) (
  .showLower 23 ⟨7,2⟩ case16n16q9 (
  .split 3 ⟨0,0⟩ (
  .split 5 ⟨0,0⟩ (
  .showUpper 34 ⟨3,1⟩ case16n16q91 (
  .showLower 8 ⟨1,0⟩ case16n16q100 (
  .showUpper 35 ⟨1,0⟩ case16n16q100 (
  .showUpper 38 ⟨3,1⟩ case16n16q121 (
  .showUpper 24 ⟨6,1⟩ case16n16q151 (
  .showLower 32 ⟨5,1⟩ case16n16q73 (
  .clash case16n16q77))))))) (
  .split 8 ⟨0,0⟩ (
  .showUpper 29 ⟨3,1⟩ case16n16q48 (
  .showUpper 35 ⟨1,0⟩ case16n16q100 (
  .showUpper 20 ⟨7,2⟩ case16n16q684 (
  .showUpper 32 ⟨4,1⟩ case16n16q687 (
  .showUpper 24 ⟨6,1⟩ case16n16q102 (
  .showLower 37 ⟨2,0⟩ case16n16q150 (
  .clash case16n16q197))))))) (
  .showUpper 7 ⟨0,0⟩ case16n16q3 (
  .showLower 32 ⟨5,1⟩ case16n16q73 (
  .showUpper 37 ⟨1,0⟩ case16n16q115 (
  .showLower 24 ⟨7,1⟩ case16n16q77 (
  .clash case16n16q196))))))) (
  .showUpper 7 ⟨0,0⟩ case16n16q7 (
  .showLower 22 ⟨7,1⟩ case16n16q7 (
  .showUpper 5 ⟨0,0⟩ case16n16q9 (
  .showUpper 37 ⟨2,0⟩ case16n16q115 (
  .showLower 35 ⟨2,0⟩ case16n16q150 (
  .clash case16n16q100)))))))))))))))))))))))))) (
  .showLower 33 ⟨5,1⟩ case16n16q82 (
  .showLower 22 ⟨7,1⟩ case16n16q87 (
  .showLower 26 ⟨2,0⟩ case16n16q29 (
  .showLower 37 ⟨2,0⟩ case16n16q117 (
  .split 16 ⟨2,1⟩ (
  .showUpper 25 ⟨4,1⟩ case16n16q14 (
  .showUpper 28 ⟨3,1⟩ case16n16q42 (
  .showUpper 20 ⟨9,2⟩ case16n16q16 (
  .showLower 35 ⟨2,0⟩ case16n16q137 (
  .showUpper 29 ⟨4,1⟩ case16n16q428 (
  .showLower 8 ⟨1,0⟩ case16n16q100 (
  .clash case16n16q47))))))) (
  .showLower 38 ⟨3,1⟩ case16n16q120 (
  .split 17 ⟨0,0⟩ (
  .showLower 11 ⟨1,0⟩ case16n16q27 (
  .showUpper 26 ⟨2,0⟩ case16n16q27 (
  .showUpper 28 ⟨3,1⟩ case16n16q42 (
  .showLower 7 ⟨1,0⟩ case16n16q115 (
  .showLower 3 ⟨1,0⟩ case16n16q115 (
  .showUpper 37 ⟨2,0⟩ case16n16q115 (
  .showUpper 22 ⟨7,1⟩ case16n16q139 (
  .clash case16n16q7)))))))) (
  .showLower 28 ⟨4,1⟩ case16n16q41 (
  .showLower 32 ⟨5,1⟩ case16n16q195 (
  .split 11 ⟨0,0⟩ (
  .showUpper 26 ⟨2,0⟩ case16n16q27 (
  .showUpper 27 ⟨4,1⟩ case16n16q33 (
  .showUpper 36 ⟨5,1⟩ case16n16q106 (
  .showUpper 23 ⟨9,2⟩ case16n16q138 (
  .showUpper 23 ⟨8,2⟩ case16n16q207 (
  .showUpper 34 ⟨4,1⟩ case16n16q94 (
  .showUpper 5 ⟨0,0⟩ case16n16q90 (
  .showLower 8 ⟨1,0⟩ case16n16q100 (
  .showUpper 35 ⟨1,0⟩ case16n16q100 (
  .showLower 20 ⟨9,2⟩ case16n16q3 (
  .showUpper 24 ⟨6,1⟩ case16n16q102 (
  .showUpper 32 ⟨5,1⟩ case16n16q77 (
  .showLower 20 ⟨10,2⟩ case16n16q202 (
  .showLower 25 ⟨5,1⟩ case16n16q203 (
  .showUpper 7 ⟨0,0⟩ case16n16q73 (
  .showLower 15 ⟨1,0⟩ case16n16q14 (
  .showLower 3 ⟨1,0⟩ case16n16q115 (
  .clash case16n16q9)))))))))))))))))) (
  .showUpper 15 ⟨0,0⟩ case16n16q1 (
  .showUpper 27 ⟨4,1⟩ case16n16q33 (
  .showUpper 25 ⟨4,1⟩ case16n16q14 (
  .showUpper 23 ⟨9,2⟩ case16n16q35 (
  .showUpper 23 ⟨8,2⟩ case16n16q207 (
  .showUpper 20 ⟨9,2⟩ case16n16q16 (
  .showUpper 5 ⟨0,0⟩ case16n16q9 (
  .showUpper 3 ⟨0,0⟩ case16n16q9 (
  .showUpper 38 ⟨3,1⟩ case16n16q121 (
  .showUpper 24 ⟨6,1⟩ case16n16q330 (
  .showLower 20 ⟨9,2⟩ case16n16q77 (
  .clash case16n16q202)))))))))))))))))))))))))))))),
  []⟩

public theorem case16n16ok :
    case16n16data.check series5 case16n16load case16n16labels=true := by decide +kernel

public theorem case16n16no (o : series5.Valid ι F) (h : Geometry (series5.t.val ι) F) :
    ¬NodeP F (values ι case16n16load) case16n16labels :=
  StepP.reject o h case16n16ok trivial

public def case16n15q13 : SourceP := .link 26 [0,18,12,9,17,4] false
public def case16n15q16 : SourceP := .link 27 [16,18,17] true
public def case16n15q18 : SourceP := .rule (.triangle (.old 1046528) (.old 984960) .latest)
public def case16n15q24 : SourceP := .rule (.three (.old 1046528) (.old 583264) .latest)
public def case16n15q25 : SourceP := .rule (.triangle (.old 1046528) (.old 583264) .latest)
public def case16n15q48 : SourceP := .rule (.outside (.old 246610) .latest (.old 1046528))
public def case16n15q52 : SourceP := .link 31 [18,12,17] true
public def case16n15q55 : SourceP := .rule (.triangle (.old 963089) .latest (.old 1046528))
public def case16n15q56 : SourceP := .rule (.triangle (.old 1046528) .latest (.old 963089))
public def case16n15q92 : SourceP := .link 36 [18,9,17] false
public def case16n15q96 : SourceP := .rule (.outside (.old 984960) (.old 963089) .latest)
public def case16n15q101 : SourceP := .link 37 [10,14] false
public def case16n15q106 : SourceP := .rule (.outside (.old 316696) .latest (.old 583264))
public def case16n15q110 : SourceP := .link 38 [10,6] true
public def case16n15q118 : SourceP := .link 39 [14,6,9] false
public def case16n15q124 : SourceP := .rule (.three (.old 583264) (.old 963089) .latest)
public def case16n15q155 : SourceP := .rule (.outside (.old 246610) .latest (.old 210004))
public def case16n15q159 : SourceP := .link 44 [12,17,4] true
public def case16n15q177 : SourceP := .link 46 [16,17] false
public def case16n15q214 : SourceP := .rule (.four (.old 583264) (.old 210004) (.old 963089) .latest)
public def case16n15q287 : SourceP := .rule (.fixed (.old 1046528) (.old 583264) (.old 984960) .latest (.excludeSize ⟨9,2⟩))
public def case16n15q302 : SourceP := .rule (.incidenceEq (.old 1046528) (.old 583264) (.old 316696) (.old 246610) .latest 0)
public def case16n15q303 : SourceP := .rule (.incidenceEq (.old 1046528) (.old 583264) (.old 316696) (.old 246610) .latest 1)
public def case16n15q447 : SourceP := .rule (.incidenceEq (.old 1046528) (.old 210004) (.old 246610) .latest (.old 583264) 2)

public def case16n15load : List Ray := [⟨14,3⟩,⟨14,3⟩,⟨14,3⟩,⟨14,3⟩,⟨1,0⟩,⟨14,3⟩,⟨1,0⟩,⟨14,3⟩,⟨1,0⟩,⟨1,0⟩,⟨4,1⟩,⟨14,3⟩,⟨1,0⟩,⟨1,0⟩,⟨1,0⟩,⟨3,1⟩,⟨1,0⟩,⟨3,1⟩,⟨1,0⟩,⟨1,0⟩]
public def case16n15labels : List ℕ := [963089,246610,210004,316696,583264,984960,1046528]
public def case16n15data : StepP :=
  ⟨[⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨3,1⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩],⟨0x200100000000000001010000000000002020000000000000210000000000000041000000000000006000000000000000300000000000000020210000000000002101000000000000300500000000000041010000000000000411000000000000014100000000000004240000000000000044000000000000044000000000000060200000000000003030000000000000304000000000000040500000000000000060000000000000610000000000000034000000000000003100000000000000450000000000000070000000000000006121100000000000343520000000000031454000000000004551800000000000046600000000000070780000000000007580000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001,53,265,0x1600000000080000001900000000090000002e0d0000000000000000000000000a000029000000002f000e0000230000000020000000220000002400000000001e2a00000b000000000000000000250000300034000000000f0000000000000000000011002d000000000000000000000000180000320000000000003300001c0000000000070000000000000c0000130000000017000000000000000000001528001d0000000000000000000000000000000000100000001f1a00000000000000000000000600000000122b00000000000000000000000000000000001400001b00002c00050000002600000000000000000031000400210000000000030000000200010027⟩,⟨⟨0x60606060606060000000000000000000000000000000000000000,0x10101010101010000000000000000000000000000000000000000⟩,⟨0x4020404020404050506030306030505050608060505050503050a0a0a0a0a0a0a00010301000100010e0401010e010e010e0e0e0e,0x100010100010101010100000100010101010201010101010001020202020202020000010000000000030100000300030003030303⟩⟩,
  .showLower 14 ⟨1,0⟩ case16n15q24 (
  .showUpper 20 ⟨6,1⟩ case16n15q25 (
  .showUpper 22 ⟨6,1⟩ case16n15q25 (
  .showLower 31 ⟨5,1⟩ case16n15q55 (
  .showUpper 26 ⟨6,1⟩ case16n15q56 (
  .showLower 9 ⟨1,0⟩ case16n15q124 (
  .showUpper 23 ⟨6,1⟩ case16n15q302 (
  .showUpper 25 ⟨6,1⟩ case16n15q303 (
  .showUpper 30 ⟨4,1⟩ case16n15q48 (
  .showUpper 37 ⟨4,1⟩ case16n15q106 (
  .showLower 18 ⟨1,0⟩ case16n15q52 (
  .showLower 12 ⟨1,0⟩ case16n15q52 (
  .showLower 17 ⟨3,1⟩ case16n15q52 (
  .showUpper 4 ⟨0,0⟩ case16n15q13 (
  .showLower 36 ⟨5,1⟩ case16n15q92 (
  .showUpper 10 ⟨3,1⟩ case16n15q101 (
  .showUpper 38 ⟨4,1⟩ case16n15q110 (
  .showLower 39 ⟨2,0⟩ case16n15q118 (
  .showUpper 44 ⟨4,1⟩ case16n15q159 (
  .showLower 21 ⟨9,2⟩ case16n15q96 (
  .showUpper 24 ⟨8,2⟩ case16n15q214 (
  .showUpper 43 ⟨4,1⟩ case16n15q155 (
  .showUpper 46 ⟨3,1⟩ case16n15q447 (
  .showUpper 16 ⟨0,0⟩ case16n15q177 (
  .showUpper 27 ⟨4,1⟩ case16n15q16 (
  .showUpper 21 ⟨9,2⟩ case16n15q18 (
  .clash case16n15q287)))))))))))))))))))))))))),
  []⟩

public theorem case16n15ok :
    case16n15data.check series5 case16n15load case16n15labels=true := by decide +kernel

public theorem case16n15no (o : series5.Valid ι F) (h : Geometry (series5.t.val ι) F) :
    ¬NodeP F (values ι case16n15load) case16n15labels :=
  StepP.reject o h case16n15ok trivial

public def case16n14q24 : SourceP := .rule (.three (.old 1046528) (.old 583264) .latest)
public def case16n14q25 : SourceP := .rule (.triangle (.old 1046528) (.old 583264) .latest)
public def case16n14q52 : SourceP := .link 31 [18,12,17] true
public def case16n14q55 : SourceP := .rule (.triangle (.old 962881) .latest (.old 1046528))
public def case16n14q56 : SourceP := .rule (.triangle (.old 1046528) .latest (.old 962881))
public def case16n14q101 : SourceP := .link 37 [10,14] false
public def case16n14q106 : SourceP := .rule (.outside (.old 316696) .latest (.old 583264))
public def case16n14q110 : SourceP := .link 38 [10,6] true
public def case16n14q124 : SourceP := .rule (.three (.old 583264) (.old 962881) .latest)
public def case16n14q158 : SourceP := .link 44 [12,17,6] false
public def case16n14q162 : SourceP := .rule (.outside (.old 210004) (.old 962881) .latest)
public def case16n14q185 : SourceP := .rule (.four (.old 1046528) (.old 583264) (.old 210004) .latest)
public def case16n14q292 : SourceP := .rule (.fixed (.old 1046528) (.old 583264) (.old 210004) .latest (.excludeSize ⟨9,2⟩))
public def case16n14q302 : SourceP := .rule (.incidenceEq (.old 1046528) (.old 583264) (.old 316696) (.old 246610) .latest 0)

public def case16n14load : List Ray := [⟨14,3⟩,⟨14,3⟩,⟨14,3⟩,⟨14,3⟩,⟨1,0⟩,⟨14,3⟩,⟨1,0⟩,⟨14,3⟩,⟨1,0⟩,⟨1,0⟩,⟨4,1⟩,⟨14,3⟩,⟨1,0⟩,⟨1,0⟩,⟨1,0⟩,⟨3,1⟩,⟨1,0⟩,⟨3,1⟩,⟨1,0⟩,⟨1,0⟩]
public def case16n14labels : List ℕ := [962881,246610,210004,316696,583264,984960,1046528]
public def case16n14data : StepP :=
  ⟨[⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨3,1⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩],⟨0x200400000000000020100000000000004010000000000000210000000000000041000000000000006000000000000000300000000000000020140000000000002104000000000000300500000000000041100000000000000411000000000000014100000000000004240000000000000044000000000000044000000000000060100000000000003030000000000000304000000000000040500000000000000060000000000000610000000000000034000000000000003100000000000000450000000000000070000000000000006114100000000000343520000000000031454000000000004551800000000000046600000000000070780000000000007580000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001,53,311,0x25000000000000170000002000001600000000180012002a00000000000000000000001e0000000000000000002c0008000013000000000000000000000000000000001c00000000000000003210000000000000000000000000000e00000000000034000023090000000000003100000000000000001900000b0000000000001a0029000000000000271f00140000280000000026000000002d000022000000000011000000002b000000000000000700000000000000000000000000000f2f00001d00000d00000000000000000000000000000a000000003300000000150000000000000000000000000000000006000000000000242e00000c000000000000000000000000000000000000000005000000001b000030000000000000000400000000000000032100000200010000⟩,⟨⟨0x60606060606060000000000000000000000000000000000000000,0x10101010101010000000000000000000000000000000000000000⟩,⟨0x4040204020404050506030306030505050608060505050503050a0a0a0a0a0a0a00010301000100010e0401010e010e010e0e0e0e,0x101000100010101010100000100010101010201010101010001020202020202020000010000000000030100000300030003030303⟩⟩,
  .showLower 14 ⟨1,0⟩ case16n14q24 (
  .showUpper 22 ⟨6,1⟩ case16n14q25 (
  .showLower 31 ⟨5,1⟩ case16n14q55 (
  .showUpper 26 ⟨6,1⟩ case16n14q56 (
  .showLower 6 ⟨1,0⟩ case16n14q124 (
  .showUpper 23 ⟨6,1⟩ case16n14q302 (
  .showUpper 37 ⟨4,1⟩ case16n14q106 (
  .showLower 12 ⟨1,0⟩ case16n14q52 (
  .showLower 17 ⟨3,1⟩ case16n14q52 (
  .showUpper 10 ⟨3,1⟩ case16n14q101 (
  .showUpper 38 ⟨4,1⟩ case16n14q110 (
  .showUpper 24 ⟨9,2⟩ case16n14q185 (
  .showLower 44 ⟨5,1⟩ case16n14q158 (
  .showLower 24 ⟨9,2⟩ case16n14q162 (
  .clash case16n14q292)))))))))))))),
  []⟩

public theorem case16n14ok :
    case16n14data.check series5 case16n14load case16n14labels=true := by decide +kernel

public theorem case16n14no (o : series5.Valid ι F) (h : Geometry (series5.t.val ι) F) :
    ¬NodeP F (values ι case16n14load) case16n14labels :=
  StepP.reject o h case16n14ok trivial

public def case16n13q24 : SourceP := .rule (.three (.old 1046528) (.old 583264) .latest)
public def case16n13q25 : SourceP := .rule (.triangle (.old 1046528) (.old 583264) .latest)
public def case16n13q101 : SourceP := .link 37 [10,14] false
public def case16n13q106 : SourceP := .rule (.outside (.old 316696) .latest (.old 583264))
public def case16n13q110 : SourceP := .link 38 [10,6] true
public def case16n13q125 : SourceP := .link 40 [9,6] true
public def case16n13q139 : SourceP := .link 42 [14,8,4] false
public def case16n13q146 : SourceP := .link 43 [12,8,4] true
public def case16n13q147 : SourceP := .rule (.three (.old 316696) (.old 693073) .latest)
public def case16n13q148 : SourceP := .rule (.triangle (.old 316696) (.old 693073) .latest)
public def case16n13q160 : SourceP := .link 45 [12,17,6,4] false
public def case16n13q164 : SourceP := .rule (.outside (.old 210004) (.old 693073) .latest)
public def case16n13q170 : SourceP := .link 46 [9,8,17,6,4] true
public def case16n13q185 : SourceP := .rule (.four (.old 1046528) (.old 583264) (.old 210004) .latest)
public def case16n13q206 : SourceP := .rule (.four (.old 583264) (.old 316696) (.old 693073) .latest)
public def case16n13q215 : SourceP := .link 49 [8,4] true
public def case16n13q216 : SourceP := .rule (.four (.old 316696) (.old 246610) (.old 693073) .latest)
public def case16n13q289 : SourceP := .rule (.fixed (.old 1046528) (.old 583264) (.old 210004) .latest (.excludeSize ⟨9,2⟩))
public def case16n13q299 : SourceP := .rule (.incidenceEq (.old 1046528) (.old 583264) (.old 316696) (.old 246610) .latest 0)
public def case16n13q301 : SourceP := .rule (.incidenceEq (.old 1046528) (.old 583264) (.old 316696) (.old 246610) .latest 2)

public def case16n13load : List Ray := [⟨14,3⟩,⟨14,3⟩,⟨14,3⟩,⟨14,3⟩,⟨1,0⟩,⟨14,3⟩,⟨1,0⟩,⟨14,3⟩,⟨1,0⟩,⟨1,0⟩,⟨4,1⟩,⟨14,3⟩,⟨1,0⟩,⟨1,0⟩,⟨1,0⟩,⟨3,1⟩,⟨1,0⟩,⟨3,1⟩,⟨1,0⟩,⟨1,0⟩]
public def case16n13labels : List ℕ := [693073,246610,210004,316696,583264,984960,1046528]
public def case16n13data : StepP :=
  ⟨[⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨3,1⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩],⟨0x2005000000000000001100000000000001010000000000003000000000000000203500000000000021050000000000003005000000000000011100000000000004110000000000000141000000000000002400000000000004240000000000000044000000000000044000000000000020300000000000003030000000000000304000000000000040500000000000000060000000000000210000000000000034000000000000003100000000000000450000000000000070000000000000002135100000000000343520000000000031454000000000004551800000000000046600000000000070780000000000007580000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001,51,321,0x2e0000000000000000000000000000000000000000000000002a000023000000000000000000310000002700000000000000300000000828000020000000000000000c000000000000002c001a00000024000000000018000000000000220000000000000000120000002100000000000000002b000000090000000000003200000000000000000000000000001e000d000017000000000000002f00000000000000000000001c0000000000000000000000000000000700002600000b00000000000000000000000000002d0000110000140000000000130000000000000000000000000000001d00000000250000000000000000000600000a00000000190000001000000000000000001b0000160000150000000005000000001f0f0000000000000000000400000e00000000030000000200010029⟩,⟨⟨0x60606060606060000000000000000000000000000000000000000,0x10101010101010000000000000000000000000000000000000000⟩,⟨0x502020407060603030602030505050608060504050503050a0a0a0a0a0a0a00010301000100010e0401010e010e010e0e0e0e,0x10000010101010000010000010101010201010101010001020202020202020000010000000000030100000300030003030303⟩⟩,
  .showLower 14 ⟨1,0⟩ case16n13q24 (
  .showUpper 22 ⟨6,1⟩ case16n13q25 (
  .showLower 43 ⟨1,0⟩ case16n13q147 (
  .showUpper 23 ⟨6,1⟩ case16n13q299 (
  .showUpper 42 ⟨1,0⟩ case16n13q301 (
  .showUpper 37 ⟨4,1⟩ case16n13q106 (
  .showUpper 10 ⟨3,1⟩ case16n13q101 (
  .showUpper 38 ⟨4,1⟩ case16n13q110 (
  .showUpper 24 ⟨9,2⟩ case16n13q185 (
  .showUpper 8 ⟨0,0⟩ case16n13q139 (
  .showUpper 4 ⟨0,0⟩ case16n13q139 (
  .showUpper 24 ⟨8,2⟩ case16n13q289 (
  .showLower 12 ⟨1,0⟩ case16n13q146 (
  .showUpper 43 ⟨1,0⟩ case16n13q146 (
  .showUpper 49 ⟨0,0⟩ case16n13q215 (
  .showUpper 26 ⟨6,1⟩ case16n13q148 (
  .showLower 40 ⟨2,0⟩ case16n13q206 (
  .showLower 46 ⟨5,1⟩ case16n13q216 (
  .showUpper 45 ⟨4,1⟩ case16n13q164 (
  .showLower 6 ⟨1,0⟩ case16n13q125 (
  .showLower 17 ⟨3,1⟩ case16n13q170 (
  .clash case16n13q160))))))))))))))))))))),
  []⟩

public theorem case16n13ok :
    case16n13data.check series5 case16n13load case16n13labels=true := by decide +kernel

public theorem case16n13no (o : series5.Valid ι F) (h : Geometry (series5.t.val ι) F) :
    ¬NodeP F (values ι case16n13load) case16n13labels :=
  StepP.reject o h case16n13ok trivial

public def case16n12q24 : SourceP := .rule (.three (.old 1046528) (.old 583264) .latest)
public def case16n12q25 : SourceP := .rule (.triangle (.old 1046528) (.old 583264) .latest)
public def case16n12q67 : SourceP := .link 33 [10,18,8] true
public def case16n12q92 : SourceP := .link 36 [18,9,8,17] false
public def case16n12q96 : SourceP := .rule (.outside (.old 984960) (.old 435025) .latest)
public def case16n12q101 : SourceP := .link 37 [10,14] false
public def case16n12q106 : SourceP := .rule (.outside (.old 316696) .latest (.old 583264))
public def case16n12q125 : SourceP := .link 40 [9,6] true
public def case16n12q139 : SourceP := .link 42 [14,8,4] false
public def case16n12q146 : SourceP := .link 43 [18,8,4] true
public def case16n12q147 : SourceP := .rule (.three (.old 316696) (.old 435025) .latest)
public def case16n12q148 : SourceP := .rule (.triangle (.old 316696) (.old 435025) .latest)
public def case16n12q170 : SourceP := .link 46 [9,8,17,6,4] true
public def case16n12q210 : SourceP := .rule (.four (.old 583264) (.old 316696) (.old 435025) .latest)
public def case16n12q217 : SourceP := .link 50 [8,4] true
public def case16n12q218 : SourceP := .rule (.four (.old 316696) (.old 246610) (.old 435025) .latest)
public def case16n12q299 : SourceP := .rule (.incidenceEq (.old 1046528) (.old 583264) (.old 316696) (.old 246610) .latest 0)
public def case16n12q301 : SourceP := .rule (.incidenceEq (.old 1046528) (.old 583264) (.old 316696) (.old 246610) .latest 2)
public def case16n12q1514 : SourceP := .rule (.fixed (.old 316696) (.old 246610) (.old 984960) .latest .high)
public def case16n12q1515 : SourceP := .rule (.fixed (.old 316696) (.old 246610) (.old 984960) .latest (.excludeSize ⟨9,2⟩))

public def case16n12load : List Ray := [⟨14,3⟩,⟨14,3⟩,⟨14,3⟩,⟨14,3⟩,⟨1,0⟩,⟨14,3⟩,⟨1,0⟩,⟨14,3⟩,⟨1,0⟩,⟨1,0⟩,⟨4,1⟩,⟨14,3⟩,⟨1,0⟩,⟨1,0⟩,⟨1,0⟩,⟨3,1⟩,⟨1,0⟩,⟨3,1⟩,⟨1,0⟩,⟨1,0⟩]
public def case16n12labels : List ℕ := [435025,246610,210004,316696,583264,984960,1046528]
public def case16n12data : StepP :=
  ⟨[⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨3,1⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩],⟨0x11000000000000203000000000000040100000000000003000000000000000203500000000000020050000000000003005000000000000401100000000000004110000000000000141000000000000002400000000000004240000000000000044000000000000044000000000000060300000000000003030000000000000304000000000000040500000000000000060000000000000600000000000000034000000000000003100000000000000450000000000000070000000000000006035100000000000343520000000000031454000000000004551800000000000046600000000000070780000000000007580000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001,51,213,0x170000000000311e00190000000000300e0000000000000000001c0000000022000f0000000000000a00000000001500001b00000000002d212512000000280000240010000000000000230000000027000b00000700000016000000000000000000001400000000000000000000001800000d00001300000000002c0000090000000000000000110000002e00000000000000000600000000321d00000000000000000c0000002000082a00000000000000000005000000000000002926000000001f00041a00000000002f03000000020001002b⟩,⟨⟨0x60606060606060000000000000000000000000000000000000000,0x10101010101010000000000000000000000000000000000000000⟩,⟨0x205020407050603030602030505060608060504050503050a0a0a0a0a0a0a00010301000100010e0401010e010e010e0e0e0e,0x100010101010000010000010101010201010101010001020202020202020000010000000000030100000300030003030303⟩⟩,
  .showLower 14 ⟨1,0⟩ case16n12q24 (
  .showUpper 22 ⟨6,1⟩ case16n12q25 (
  .showLower 43 ⟨1,0⟩ case16n12q147 (
  .showUpper 23 ⟨6,1⟩ case16n12q299 (
  .showUpper 42 ⟨1,0⟩ case16n12q301 (
  .showUpper 37 ⟨4,1⟩ case16n12q106 (
  .showUpper 10 ⟨3,1⟩ case16n12q101 (
  .showUpper 8 ⟨0,0⟩ case16n12q139 (
  .showUpper 4 ⟨0,0⟩ case16n12q139 (
  .showUpper 33 ⟨4,1⟩ case16n12q67 (
  .showLower 18 ⟨1,0⟩ case16n12q146 (
  .showUpper 43 ⟨1,0⟩ case16n12q146 (
  .showUpper 50 ⟨0,0⟩ case16n12q217 (
  .showUpper 21 ⟨9,2⟩ case16n12q1514 (
  .showUpper 21 ⟨8,2⟩ case16n12q1515 (
  .showUpper 26 ⟨6,1⟩ case16n12q148 (
  .showLower 40 ⟨2,0⟩ case16n12q210 (
  .showLower 46 ⟨5,1⟩ case16n12q218 (
  .showUpper 36 ⟨4,1⟩ case16n12q96 (
  .showLower 9 ⟨1,0⟩ case16n12q125 (
  .showLower 17 ⟨3,1⟩ case16n12q170 (
  .clash case16n12q92))))))))))))))))))))),
  []⟩

public theorem case16n12ok :
    case16n12data.check series5 case16n12load case16n12labels=true := by decide +kernel

public theorem case16n12no (o : series5.Valid ι F) (h : Geometry (series5.t.val ι) F) :
    ¬NodeP F (values ι case16n12load) case16n12labels :=
  StepP.reject o h case16n12ok trivial

public def case16n11q1 : SourceP := .link 17 [10,16,15,12,11,13,14] false
public def case16n11q3 : SourceP := .link 18 [6,16,15,8,7,14] false
public def case16n11q5 : SourceP := .link 19 [4,16,12,8,13,5] false
public def case16n11q7 : SourceP := .link 20 [2,15,11,7,13,3] false
public def case16n11q9 : SourceP := .link 21 [1,12,11,14,5,3] false
public def case16n11q11 : SourceP := .link 22 [0,8,7,13,14,5,3] false
public def case16n11q13 : SourceP := .link 23 [16,15,14] false
public def case16n11q14 : SourceP := .link 23 [16,15,14] true
public def case16n11q22 : SourceP := .link 24 [16,12,13] false
public def case16n11q23 : SourceP := .link 24 [16,12,13] true
public def case16n11q25 : SourceP := .rule (.triangle (.old 130048) (.old 78640) .latest)
public def case16n11q26 : SourceP := .rule (.outside (.old 130048) (.old 78640) .latest)
public def case16n11q31 : SourceP := .link 25 [15,11,13] false
public def case16n11q32 : SourceP := .link 25 [15,11,13] true
public def case16n11q34 : SourceP := .rule (.triangle (.old 130048) (.old 43660) .latest)
public def case16n11q35 : SourceP := .rule (.outside (.old 130048) (.old 43660) .latest)
public def case16n11q49 : SourceP := .link 27 [13,14] false
public def case16n11q57 : SourceP := .link 28 [16,8] false
public def case16n11q58 : SourceP := .link 28 [16,8] true
public def case16n11q59 : SourceP := .rule (.three (.old 115648) (.old 78640) .latest)
public def case16n11q60 : SourceP := .rule (.triangle (.old 115648) (.old 78640) .latest)
public def case16n11q64 : SourceP := .link 29 [15,7] true
public def case16n11q65 : SourceP := .rule (.three (.old 115648) (.old 43660) .latest)
public def case16n11q71 : SourceP := .rule (.triangle (.old 23082) .latest (.old 115648))
public def case16n11q72 : SourceP := .rule (.triangle (.old 115648) .latest (.old 23082))
public def case16n11q73 : SourceP := .link 30 [8,7,14] false
public def case16n11q74 : SourceP := .link 30 [8,7,14] true
public def case16n11q84 : SourceP := .rule (.triangle (.old 43660) .latest (.old 78640))
public def case16n11q85 : SourceP := .rule (.triangle (.old 78640) .latest (.old 43660))
public def case16n11q87 : SourceP := .link 31 [12,5] true
public def case16n11q88 : SourceP := .rule (.three (.old 78640) (.old 23082) .latest)
public def case16n11q93 : SourceP := .link 32 [8,13,5] true
public def case16n11q101 : SourceP := .link 33 [11,3] false
public def case16n11q102 : SourceP := .link 33 [11,3] true
public def case16n11q103 : SourceP := .rule (.three (.old 43660) (.old 23082) .latest)
public def case16n11q108 : SourceP := .link 34 [7,13,3] true
public def case16n11q125 : SourceP := .rule (.four (.old 130048) (.old 115648) (.old 78640) .latest)
public def case16n11q126 : SourceP := .rule (.four (.old 130048) (.old 115648) (.old 43660) .latest)
public def case16n11q135 : SourceP := .rule (.four (.old 115648) (.old 78640) (.old 43660) .latest)
public def case16n11q136 : SourceP := .rule (.four (.old 115648) (.old 78640) (.old 23082) .latest)
public def case16n11q137 : SourceP := .rule (.four (.old 115648) (.old 78640) (.old 25001) .latest)
public def case16n11q138 : SourceP := .rule (.four (.old 115648) (.old 43660) (.old 23082) .latest)
public def case16n11q139 : SourceP := .rule (.four (.old 115648) (.old 43660) (.old 25001) .latest)
public def case16n11q147 : SourceP := .rule (.transfer (.old 130048) (.old 115648) (.old 78640) (.old 43660) .latest .high)
public def case16n11q196 : SourceP := .rule (.incidenceEq (.old 130048) (.old 115648) (.old 25001) .latest (.old 43660) 5)
public def case16n11q330 : SourceP := .rule (.incidenceEq (.old 130048) (.old 23082) (.old 115648) .latest (.old 43660) 5)
public def case16n11q493 : SourceP := .rule (.incidenceEq (.old 115648) (.old 78640) (.old 43660) (.old 23082) .latest 2)
public def case16n11q575 : SourceP := .rule (.transfer (.old 115648) (.old 25001) (.old 78640) (.old 43660) .latest .high)
public def case16n11q597 : SourceP := .rule (.incidenceEq (.old 115648) (.old 25001) (.old 130048) .latest (.old 43660) 5)
public def case16n11q939 : SourceP := .rule (.incidenceEq (.old 43660) (.old 23082) (.old 115648) (.old 78640) .latest 2)

public def case16n11load : List Ray := [⟨14,3⟩,⟨14,3⟩,⟨14,3⟩,⟨1,0⟩,⟨14,3⟩,⟨1,0⟩,⟨14,3⟩,⟨1,0⟩,⟨1,0⟩,⟨4,1⟩,⟨14,3⟩,⟨1,0⟩,⟨1,0⟩,⟨4,1⟩,⟨4,1⟩,⟨1,0⟩,⟨1,0⟩]
public def case16n11labels : List ℕ := [25001,23082,43660,78640,115648,130048]
public def case16n11data : StepP :=
  ⟨[⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨4,1⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩],⟨0x4028000000000000208800000000000008080000000000002120000000000000102000000000000041800000000000008080000000000001010000000000000060000000000000005800000000000000a8000000000000013000000000000001c00000000000000061a9000000000000582a000000000000a88c0000000000013130000000000001c1c0000000000001fc0000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001,36,183,0x1300000000000000000000000000000000000000000000000900001400000d1d00230000000000001700070000000000000000001100001e00160000000a0000000000001f000000000e001c0022000000000000000000000000000000000000000800000c0000000000060020150000000000001b0000000018000000000021000000000000000b0000050000120000000000001000001a000004000000000f0000030000000219010000⟩,⟨⟨0x606060606060000000000000000000000000000000000,0x101010101010000000000000000000000000000000000⟩,⟨0x60502050206020207060505060a0a0a0a0a0a0101040301010e0001010e010e010e0e0e,0x10100010001000002010101010202020202020000010100000300000003000300030303⟩⟩,
  .showLower 28 ⟨1,0⟩ case16n11q59 (
  .showUpper 18 ⟨7,1⟩ case16n11q60 (
  .showLower 29 ⟨1,0⟩ case16n11q65 (
  .showLower 14 ⟨3,1⟩ case16n11q71 (
  .showLower 13 ⟨3,1⟩ case16n11q84 (
  .showUpper 19 ⟨6,1⟩ case16n11q84 (
  .showUpper 20 ⟨6,1⟩ case16n11q85 (
  .showLower 31 ⟨1,0⟩ case16n11q88 (
  .showLower 33 ⟨1,0⟩ case16n11q103 (
  .showUpper 23 ⟨5,1⟩ case16n11q147 (
  .showUpper 30 ⟨5,1⟩ case16n11q575 (
  .split 14 ⟨3,1⟩ (
  .showUpper 18 ⟨6,1⟩ case16n11q71 (
  .showUpper 21 ⟨6,1⟩ case16n11q72 (
  .split 16 ⟨0,0⟩ (
  .showUpper 23 ⟨4,1⟩ case16n11q14 (
  .showUpper 24 ⟨4,1⟩ case16n11q23 (
  .showLower 8 ⟨1,0⟩ case16n11q58 (
  .showUpper 28 ⟨1,0⟩ case16n11q58 (
  .showUpper 17 ⟨8,2⟩ case16n11q125 (
  .showLower 29 ⟨2,0⟩ case16n11q135 (
  .showLower 31 ⟨2,0⟩ case16n11q136 (
  .showUpper 25 ⟨4,1⟩ case16n11q35 (
  .showLower 15 ⟨1,0⟩ case16n11q64 (
  .showLower 7 ⟨1,0⟩ case16n11q64 (
  .showLower 12 ⟨1,0⟩ case16n11q87 (
  .showLower 5 ⟨1,0⟩ case16n11q87 (
  .showUpper 11 ⟨0,0⟩ case16n11q31 (
  .showUpper 10 ⟨0,0⟩ case16n11q1 (
  .showUpper 6 ⟨0,0⟩ case16n11q3 (
  .showUpper 4 ⟨0,0⟩ case16n11q5 (
  .showLower 3 ⟨1,0⟩ case16n11q102 (
  .showUpper 2 ⟨0,0⟩ case16n11q7 (
  .showUpper 1 ⟨0,0⟩ case16n11q9 (
  .showUpper 0 ⟨0,0⟩ case16n11q11 (
  .matchRow [⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨1,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨3,1⟩,⟨3,1⟩,⟨1,0⟩,⟨0,0⟩]))))))))))))))))))))) (
  .showLower 23 ⟨4,1⟩ case16n11q13 (
  .showLower 17 ⟨8,2⟩ case16n11q147 (
  .split 15 ⟨0,0⟩ (
  .showUpper 23 ⟨4,1⟩ case16n11q14 (
  .showUpper 25 ⟨4,1⟩ case16n11q32 (
  .showLower 7 ⟨1,0⟩ case16n11q64 (
  .showUpper 29 ⟨1,0⟩ case16n11q64 (
  .showUpper 17 ⟨8,2⟩ case16n11q126 (
  .showLower 25 ⟨4,1⟩ case16n11q126 (
  .showLower 28 ⟨2,0⟩ case16n11q135 (
  .showLower 33 ⟨2,0⟩ case16n11q138 (
  .showUpper 24 ⟨4,1⟩ case16n11q26 (
  .showLower 11 ⟨1,0⟩ case16n11q32 (
  .showLower 8 ⟨1,0⟩ case16n11q58 (
  .showLower 3 ⟨1,0⟩ case16n11q102 (
  .showUpper 12 ⟨0,0⟩ case16n11q22 (
  .showUpper 10 ⟨0,0⟩ case16n11q1 (
  .showUpper 2 ⟨0,0⟩ case16n11q7 (
  .showUpper 6 ⟨0,0⟩ case16n11q3 (
  .showLower 5 ⟨1,0⟩ case16n11q87 (
  .showUpper 4 ⟨0,0⟩ case16n11q5 (
  .showUpper 1 ⟨0,0⟩ case16n11q9 (
  .showUpper 0 ⟨0,0⟩ case16n11q11 (
  .matchRow [⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨1,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨3,1⟩,⟨3,1⟩,⟨0,0⟩,⟨1,0⟩]))))))))))))))))))))) (
  .showLower 23 ⟨5,1⟩ case16n11q13 (
  .showLower 17 ⟨10,2⟩ case16n11q147 (
  .showLower 25 ⟨5,1⟩ case16n11q34 (
  .showLower 24 ⟨5,1⟩ case16n11q25 (
  .showLower 11 ⟨1,0⟩ case16n11q32 (
  .showLower 12 ⟨1,0⟩ case16n11q23 (
  .showUpper 10 ⟨0,0⟩ case16n11q1 (
  .split 8 ⟨0,0⟩ (
  .showUpper 28 ⟨1,0⟩ case16n11q58 (
  .showUpper 30 ⟨4,1⟩ case16n11q74 (
  .showUpper 32 ⟨4,1⟩ case16n11q93 (
  .showUpper 22 ⟨8,2⟩ case16n11q137 (
  .showLower 29 ⟨2,0⟩ case16n11q135 (
  .showLower 31 ⟨2,0⟩ case16n11q136 (
  .showUpper 33 ⟨1,0⟩ case16n11q493 (
  .showLower 7 ⟨1,0⟩ case16n11q64 (
  .showLower 5 ⟨1,0⟩ case16n11q87 (
  .showUpper 3 ⟨0,0⟩ case16n11q101 (
  .showUpper 6 ⟨0,0⟩ case16n11q3 (
  .showUpper 2 ⟨0,0⟩ case16n11q7 (
  .showUpper 0 ⟨0,0⟩ case16n11q11 (
  .showUpper 4 ⟨0,0⟩ case16n11q5 (
  .showUpper 1 ⟨0,0⟩ case16n11q9 (
  .matchRow [⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨1,0⟩,⟨3,1⟩,⟨3,1⟩,⟨1,0⟩,⟨1,0⟩])))))))))))))))) (
  .showUpper 6 ⟨0,0⟩ case16n11q3 (
  .showUpper 7 ⟨0,0⟩ case16n11q3 (
  .showUpper 4 ⟨0,0⟩ case16n11q5 (
  .showUpper 5 ⟨0,0⟩ case16n11q5 (
  .showLower 28 ⟨2,0⟩ case16n11q57 (
  .showUpper 30 ⟨4,1⟩ case16n11q74 (
  .showUpper 29 ⟨1,0⟩ case16n11q64 (
  .showUpper 34 ⟨4,1⟩ case16n11q108 (
  .showUpper 22 ⟨8,2⟩ case16n11q139 (
  .showLower 33 ⟨2,0⟩ case16n11q939 (
  .showLower 3 ⟨1,0⟩ case16n11q102 (
  .showUpper 2 ⟨0,0⟩ case16n11q7 (
  .showUpper 1 ⟨0,0⟩ case16n11q9 (
  .showUpper 0 ⟨0,0⟩ case16n11q11 (
  .matchRow [⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨1,0⟩,⟨3,1⟩,⟨3,1⟩,⟨1,0⟩,⟨1,0⟩]))))))))))))))))))))))))))))) (
  .showLower 27 ⟨7,2⟩ case16n11q49 (
  .split 16 ⟨0,0⟩ (
  .showLower 8 ⟨1,0⟩ case16n11q58 (
  .showUpper 28 ⟨1,0⟩ case16n11q58 (
  .showUpper 7 ⟨0,0⟩ case16n11q73 (
  .showLower 30 ⟨5,1⟩ case16n11q73 (
  .showUpper 18 ⟨6,1⟩ case16n11q60 (
  .showUpper 22 ⟨9,2⟩ case16n11q196 (
  .clash case16n11q575))))))) (
  .showUpper 15 ⟨0,0⟩ case16n11q13 (
  .showLower 23 ⟨5,1⟩ case16n11q13 (
  .showUpper 17 ⟨9,2⟩ case16n11q597 (
  .showUpper 18 ⟨6,1⟩ case16n11q330 (
  .clash case16n11q147)))))))))))))))))),
  [[⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨1,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨3,1⟩,⟨3,1⟩,⟨1,0⟩,⟨0,0⟩],[⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨1,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨3,1⟩,⟨3,1⟩,⟨0,0⟩,⟨1,0⟩],[⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨1,0⟩,⟨3,1⟩,⟨3,1⟩,⟨1,0⟩,⟨1,0⟩],[⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨1,0⟩,⟨3,1⟩,⟨3,1⟩,⟨1,0⟩,⟨1,0⟩]]⟩

public theorem case16n11ok :
    case16n11data.check series5 case16n11load case16n11labels=true := by decide +kernel

public theorem case16n11no (o : series5.Valid ι F) (h : Geometry (series5.t.val ι) F) :
    ¬NodeP F (values ι case16n11load) case16n11labels :=
  StepP.reject o h case16n11ok ⟨(ContinuesP.of_child (by decide +kernel) (case16n12no o h)),⟨(ContinuesP.of_child (by decide +kernel) (case16n13no o h)),⟨(ContinuesP.of_child (by decide +kernel) (case16n14no o h)),⟨(ContinuesP.of_child (by decide +kernel) (case16n15no o h)),trivial⟩⟩⟩⟩

public def case16n10q11 : SourceP := .link 22 [0,8,15,14,12,3] false
public def case16n10q13 : SourceP := .link 23 [16,15,14] false
public def case16n10q17 : SourceP := .rule (.outside (.old 130048) (.old 115648) .latest)
public def case16n10q23 : SourceP := .link 24 [16,12] true
public def case16n10q24 : SourceP := .rule (.three (.old 130048) (.old 78640) .latest)
public def case16n10q25 : SourceP := .rule (.triangle (.old 130048) (.old 78640) .latest)
public def case16n10q29 : SourceP := .link 25 [11,15] true
public def case16n10q34 : SourceP := .link 26 [11,14,12] false
public def case16n10q38 : SourceP := .rule (.outside (.old 130048) (.old 23082) .latest)
public def case16n10q44 : SourceP := .link 27 [15,14,12] true
public def case16n10q47 : SourceP := .rule (.triangle (.old 61705) .latest (.old 130048))
public def case16n10q49 : SourceP := .rule (.triangle (.old 130048) .latest (.old 61705))
public def case16n10q52 : SourceP := .link 28 [16,9,8] true
public def case16n10q69 : SourceP := .link 30 [9,14] false
public def case16n10q78 : SourceP := .link 31 [8,15,14] true
public def case16n10q88 : SourceP := .rule (.triangle (.old 43660) .latest (.old 78640))
public def case16n10q100 : SourceP := .link 33 [8,12] true
public def case16n10q106 : SourceP := .link 34 [11,9,3] true
public def case16n10q115 : SourceP := .link 35 [15,3] true
public def case16n10q121 : SourceP := .link 36 [14,12,3] true
public def case16n10q135 : SourceP := .rule (.four (.old 130048) (.old 78640) (.old 43660) .latest)
public def case16n10q137 : SourceP := .rule (.four (.old 130048) (.old 78640) (.old 61705) .latest)
public def case16n10q139 : SourceP := .rule (.four (.old 130048) (.old 43660) (.old 61705) .latest)
public def case16n10q140 : SourceP := .link 38 [14,12] false
public def case16n10q145 : SourceP := .rule (.four (.old 115648) (.old 78640) (.old 61705) .latest)
public def case16n10q152 : SourceP := .rule (.four (.old 43660) (.old 23082) (.old 61705) .latest)
public def case16n10q155 : SourceP := .rule (.transfer (.old 130048) (.old 115648) (.old 78640) (.old 43660) .latest .high)
public def case16n10q202 : SourceP := .rule (.fixed (.old 130048) (.old 78640) (.old 115648) .latest (.excludeSize ⟨9,2⟩))
public def case16n10q294 : SourceP := .rule (.transfer (.old 130048) (.old 23082) (.old 78640) (.old 43660) .latest .high)
public def case16n10q307 : SourceP := .rule (.incidenceEq (.old 130048) (.old 23082) (.old 115648) .latest (.old 78640) 5)
public def case16n10q1132 : SourceP := .rule (.incidenceEq (.old 23082) (.old 61705) (.old 130048) .latest (.old 78640) 2)

public def case16n10load : List Ray := [⟨14,3⟩,⟨14,3⟩,⟨14,3⟩,⟨1,0⟩,⟨14,3⟩,⟨1,0⟩,⟨14,3⟩,⟨1,0⟩,⟨1,0⟩,⟨4,1⟩,⟨14,3⟩,⟨1,0⟩,⟨1,0⟩,⟨4,1⟩,⟨4,1⟩,⟨1,0⟩,⟨1,0⟩]
public def case16n10labels : List ℕ := [61705,23082,43660,78640,115648,130048]
public def case16n10data : StepP :=
  ⟨[⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨4,1⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩],⟨0x5000000000000000c000000000000000500800000000000080080000000000000a0800000000000011000000000000001220000000000000c100000000000000420000000000000082800000000000010300000000000000d000000000000000580000000000000088000000000000011000000000000001c000000000000000d1090000000000005a2a0000000000008a8c0000000000011330000000000001c3c0000000000001dc0000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001,39,203,0x1a00170000000000000024000000000000002600000000002000000010000000000000000000000000000000000000000000000014000e15001200000000000000002200000007001c0016000000000000001d0000000000000000000900001900000000000000000023000000210000000f00000000001f0000000000000d0000000000000006001b00000000001100000800000000001e000000000000000000000c00000005000000000025000000000000000b00040000000000000a031300000218010000⟩,⟨⟨0x606060606060000000000000000000000000000000000,0x101010101010000000000000000000000000000000000⟩,⟨0x50506020502050607050506060202060a0a0a0a0a0a0101040001010e0301010e010e010e0e0e,0x10101000100010102010101010000010202020202020000010000000301000003000300030303⟩⟩,
  .showLower 24 ⟨1,0⟩ case16n10q24 (
  .showUpper 17 ⟨7,1⟩ case16n10q25 (
  .showLower 9 ⟨3,1⟩ case16n10q88 (
  .showUpper 23 ⟨5,1⟩ case16n10q155 (
  .showUpper 26 ⟨5,1⟩ case16n10q294 (
  .split 15 ⟨0,0⟩ (
  .showUpper 25 ⟨1,0⟩ case16n10q29 (
  .showUpper 27 ⟨5,1⟩ case16n10q44 (
  .showUpper 35 ⟨1,0⟩ case16n10q115 (
  .showUpper 17 ⟨6,1⟩ case16n10q139 (
  .showLower 27 ⟨5,1⟩ case16n10q139 (
  .showLower 24 ⟨2,0⟩ case16n10q135 (
  .showUpper 38 ⟨4,1⟩ case16n10q1132 (
  .showLower 14 ⟨4,1⟩ case16n10q44 (
  .showLower 12 ⟨1,0⟩ case16n10q44 (
  .clash case16n10q140)))))))))) (
  .split 12 ⟨0,0⟩ (
  .showLower 16 ⟨1,0⟩ case16n10q23 (
  .showUpper 24 ⟨1,0⟩ case16n10q23 (
  .showUpper 33 ⟨1,0⟩ case16n10q100 (
  .showLower 27 ⟨5,1⟩ case16n10q137 (
  .showUpper 14 ⟨3,1⟩ case16n10q13 (
  .clash case16n10q44)))))) (
  .split 14 ⟨2,1⟩ (
  .showUpper 27 ⟨4,1⟩ case16n10q44 (
  .clash case16n10q47)) (
  .showLower 23 ⟨4,1⟩ case16n10q13 (
  .showLower 26 ⟨4,1⟩ case16n10q34 (
  .split 14 ⟨3,1⟩ (
  .showUpper 27 ⟨5,1⟩ case16n10q44 (
  .showUpper 17 ⟨6,1⟩ case16n10q47 (
  .showUpper 22 ⟨6,1⟩ case16n10q49 (
  .showLower 18 ⟨8,2⟩ case16n10q155 (
  .showLower 21 ⟨8,2⟩ case16n10q294 (
  .split 8 ⟨0,0⟩ (
  .showUpper 28 ⟨4,1⟩ case16n10q52 (
  .showUpper 31 ⟨4,1⟩ case16n10q78 (
  .showUpper 33 ⟨1,0⟩ case16n10q100 (
  .showUpper 18 ⟨8,2⟩ case16n10q145 (
  .showLower 28 ⟨4,1⟩ case16n10q145 (
  .showUpper 23 ⟨4,1⟩ case16n10q17 (
  .showLower 16 ⟨1,0⟩ case16n10q52 (
  .clash case16n10q13)))))))) (
  .showUpper 3 ⟨0,0⟩ case16n10q11 (
  .showUpper 34 ⟨4,1⟩ case16n10q106 (
  .showUpper 35 ⟨1,0⟩ case16n10q115 (
  .showUpper 36 ⟨4,1⟩ case16n10q121 (
  .showUpper 21 ⟨8,2⟩ case16n10q152 (
  .showLower 34 ⟨4,1⟩ case16n10q152 (
  .showUpper 26 ⟨4,1⟩ case16n10q38 (
  .showLower 11 ⟨1,0⟩ case16n10q106 (
  .clash case16n10q34))))))))))))))) (
  .showUpper 16 ⟨0,0⟩ case16n10q13 (
  .showLower 23 ⟨5,1⟩ case16n10q13 (
  .showLower 30 ⟨7,2⟩ case16n10q69 (
  .showUpper 18 ⟨9,2⟩ case16n10q307 (
  .showLower 18 ⟨9,2⟩ case16n10q155 (
  .showLower 24 ⟨2,0⟩ case16n10q202 (
  .clash case16n10q23))))))))))))))))),
  []⟩

public theorem case16n10ok :
    case16n10data.check series5 case16n10load case16n10labels=true := by decide +kernel

public theorem case16n10no (o : series5.Valid ι F) (h : Geometry (series5.t.val ι) F) :
    ¬NodeP F (values ι case16n10load) case16n10labels :=
  StepP.reject o h case16n10ok trivial

public def case16n9q1 : SourceP := .link 16 [9,14,12,13,11,10] false
public def case16n9q3 : SourceP := .link 17 [5,7,6,14,13] false
public def case16n9q5 : SourceP := .link 18 [3,7,12,4,11] false
public def case16n9q7 : SourceP := .link 19 [1,6,14,12,2,10] false
public def case16n9q9 : SourceP := .link 20 [0,13,4,11,2,10] false
public def case16n9q12 : SourceP := .link 21 [14,13] true
public def case16n9q14 : SourceP := .rule (.triangle (.old 65024) (.old 57824) .latest)
public def case16n9q21 : SourceP := .link 22 [12,11] true
public def case16n9q23 : SourceP := .rule (.triangle (.old 65024) (.old 39320) .latest)
public def case16n9q29 : SourceP := .link 23 [14,12,10] false
public def case16n9q30 : SourceP := .link 23 [14,12,10] true
public def case16n9q35 : SourceP := .rule (.outside (.old 21830) .latest (.old 65024))
public def case16n9q38 : SourceP := .link 24 [13,11,10] false
public def case16n9q47 : SourceP := .rule (.three (.old 57824) (.old 39320) .latest)
public def case16n9q48 : SourceP := .rule (.triangle (.old 57824) (.old 39320) .latest)
public def case16n9q52 : SourceP := .link 25 [6,14] true
public def case16n9q53 : SourceP := .rule (.three (.old 57824) (.old 21830) .latest)
public def case16n9q59 : SourceP := .rule (.triangle (.old 11541) .latest (.old 57824))
public def case16n9q63 : SourceP := .rule (.triangle (.old 21830) .latest (.old 39320))
public def case16n9q65 : SourceP := .link 26 [4,11] false
public def case16n9q66 : SourceP := .link 26 [4,11] true
public def case16n9q67 : SourceP := .rule (.three (.old 39320) (.old 11541) .latest)
public def case16n9q72 : SourceP := .link 27 [2,10] true
public def case16n9q73 : SourceP := .rule (.three (.old 21830) (.old 11541) .latest)
public def case16n9q78 : SourceP := .rule (.four (.old 65024) (.old 57824) (.old 21830) .latest)
public def case16n9q83 : SourceP := .rule (.four (.old 57824) (.old 39320) (.old 21830) .latest)
public def case16n9q84 : SourceP := .rule (.four (.old 57824) (.old 39320) (.old 11541) .latest)
public def case16n9q85 : SourceP := .rule (.four (.old 57824) (.old 21830) (.old 11541) .latest)
public def case16n9q86 : SourceP := .rule (.four (.old 39320) (.old 21830) (.old 11541) .latest)
public def case16n9q200 : SourceP := .rule (.transfer (.old 65024) (.old 11541) (.old 39320) (.old 21830) .latest .high)
public def case16n9q280 : SourceP := .rule (.fixed (.old 57824) (.old 39320) (.old 65024) .latest (.excludeSize ⟨9,2⟩))
public def case16n9q281 : SourceP := .rule (.sumLower (.old 57824) (.old 39320) (.old 65024) .latest)
public def case16n9q284 : SourceP := .rule (.incidenceEq (.old 57824) (.old 39320) (.old 21830) (.old 11541) .latest 0)
public def case16n9q285 : SourceP := .rule (.incidenceEq (.old 57824) (.old 39320) (.old 21830) (.old 11541) .latest 1)
public def case16n9q286 : SourceP := .rule (.incidenceEq (.old 57824) (.old 39320) (.old 21830) (.old 11541) .latest 2)
public def case16n9q308 : SourceP := .rule (.incidenceEq (.old 57824) (.old 21830) (.old 39320) (.old 11541) .latest 2)

public def case16n9load : List Ray := [⟨14,3⟩,⟨14,3⟩,⟨1,0⟩,⟨14,3⟩,⟨1,0⟩,⟨14,3⟩,⟨1,0⟩,⟨1,0⟩,⟨4,1⟩,⟨14,3⟩,⟨1,0⟩,⟨1,0⟩,⟨4,1⟩,⟨4,1⟩,⟨1,0⟩,⟨1,0⟩]
public def case16n9labels : List ℕ := [11541,21830,39320,57824,65024]
public def case16n9data : StepP :=
  ⟨[⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨4,1⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩],⟨0x404000000000000081000000000000040400000000000002c000000000000005400000000000000180000000000000060000000000000002c150000000000005446000000000000189800000000000060e00000000000007e000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001,28,71,0x140000060017130b00000700000e000000000c12191800000800000000160f00001b0005000a00000d0000000010110000000004090000000015000300001a0200010000⟩,⟨⟨0x60606060600000000000000000000000000000000,0x10101010100000000000000000000000000000000⟩,⟨0x20202060605050a0a0a0a0a0001040401010e0001010e010e010e0e,0x1010101020202020200000101000003000000030003000303⟩⟩,
  .showLower 7 ⟨1,0⟩ case16n9q47 (
  .showUpper 17 ⟨6,1⟩ case16n9q48 (
  .showUpper 18 ⟨6,1⟩ case16n9q48 (
  .showLower 25 ⟨1,0⟩ case16n9q53 (
  .showLower 13 ⟨3,1⟩ case16n9q59 (
  .showLower 12 ⟨3,1⟩ case16n9q63 (
  .showLower 26 ⟨1,0⟩ case16n9q67 (
  .showLower 27 ⟨1,0⟩ case16n9q73 (
  .showUpper 19 ⟨6,1⟩ case16n9q284 (
  .showUpper 20 ⟨6,1⟩ case16n9q285 (
  .showUpper 27 ⟨1,0⟩ case16n9q286 (
  .showUpper 23 ⟨5,1⟩ case16n9q35 (
  .split 12 ⟨3,1⟩ (
  .showUpper 22 ⟨4,1⟩ case16n9q21 (
  .showLower 25 ⟨2,0⟩ case16n9q83 (
  .showLower 26 ⟨2,0⟩ case16n9q86 (
  .showUpper 16 ⟨9,2⟩ case16n9q23 (
  .showLower 6 ⟨1,0⟩ case16n9q52 (
  .showLower 14 ⟨1,0⟩ case16n9q52 (
  .showLower 4 ⟨1,0⟩ case16n9q66 (
  .showLower 11 ⟨1,0⟩ case16n9q66 (
  .showUpper 24 ⟨4,1⟩ case16n9q200 (
  .showUpper 16 ⟨8,2⟩ case16n9q280 (
  .showUpper 5 ⟨0,0⟩ case16n9q3 (
  .showUpper 13 ⟨3,1⟩ case16n9q3 (
  .showUpper 3 ⟨0,0⟩ case16n9q5 (
  .showUpper 10 ⟨0,0⟩ case16n9q38 (
  .showUpper 9 ⟨0,0⟩ case16n9q1 (
  .showLower 2 ⟨1,0⟩ case16n9q72 (
  .showUpper 1 ⟨0,0⟩ case16n9q7 (
  .showUpper 0 ⟨0,0⟩ case16n9q9 (
  .matchRow [⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨1,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨3,1⟩,⟨3,1⟩,⟨1,0⟩,⟨0,0⟩]))))))))))))))))))) (
  .split 13 ⟨3,1⟩ (
  .showUpper 21 ⟨4,1⟩ case16n9q12 (
  .showLower 26 ⟨2,0⟩ case16n9q84 (
  .showLower 25 ⟨2,0⟩ case16n9q85 (
  .showUpper 16 ⟨9,2⟩ case16n9q14 (
  .showLower 11 ⟨1,0⟩ case16n9q66 (
  .showLower 14 ⟨1,0⟩ case16n9q52 (
  .showLower 16 ⟨9,2⟩ case16n9q1 (
  .clash case16n9q280)))))))) (
  .split 10 ⟨0,0⟩ (
  .showLower 2 ⟨1,0⟩ case16n9q72 (
  .split 14 ⟨0,0⟩ (
  .showUpper 21 ⟨4,1⟩ case16n9q12 (
  .showUpper 23 ⟨4,1⟩ case16n9q30 (
  .showLower 6 ⟨1,0⟩ case16n9q52 (
  .showUpper 25 ⟨1,0⟩ case16n9q52 (
  .showUpper 16 ⟨8,2⟩ case16n9q78 (
  .showUpper 5 ⟨0,0⟩ case16n9q3 (
  .showUpper 1 ⟨0,0⟩ case16n9q7 (
  .showUpper 9 ⟨0,0⟩ case16n9q1 (
  .showUpper 11 ⟨0,0⟩ case16n9q1 (
  .showLower 4 ⟨1,0⟩ case16n9q66 (
  .showUpper 3 ⟨0,0⟩ case16n9q5 (
  .showUpper 0 ⟨0,0⟩ case16n9q9 (
  .matchRow [⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨1,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨4,1⟩,⟨4,1⟩,⟨0,0⟩,⟨0,0⟩]))))))))))))) (
  .showLower 16 ⟨9,2⟩ case16n9q1 (
  .showUpper 5 ⟨0,0⟩ case16n9q3 (
  .showUpper 6 ⟨0,0⟩ case16n9q3 (
  .showUpper 1 ⟨0,0⟩ case16n9q7 (
  .showUpper 25 ⟨1,0⟩ case16n9q52 (
  .showLower 16 ⟨10,2⟩ case16n9q280 (
  .showLower 22 ⟨5,1⟩ case16n9q281 (
  .showUpper 26 ⟨1,0⟩ case16n9q308 (
  .showLower 11 ⟨1,0⟩ case16n9q21 (
  .showUpper 4 ⟨0,0⟩ case16n9q65 (
  .showUpper 9 ⟨0,0⟩ case16n9q1 (
  .showUpper 3 ⟨0,0⟩ case16n9q5 (
  .showUpper 0 ⟨0,0⟩ case16n9q9 (
  .matchRow [⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨4,1⟩,⟨4,1⟩,⟨1,0⟩,⟨0,0⟩])))))))))))))))) (
  .showLower 16 ⟨9,2⟩ case16n9q1 (
  .showUpper 14 ⟨0,0⟩ case16n9q29 (
  .showLower 16 ⟨10,2⟩ case16n9q280 (
  .showLower 21 ⟨5,1⟩ case16n9q281 (
  .clash case16n9q12))))))))))))))))))),
  [[⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨4,1⟩,⟨4,1⟩,⟨1,0⟩,⟨0,0⟩],[⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨1,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨4,1⟩,⟨4,1⟩,⟨0,0⟩,⟨0,0⟩],[⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨1,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨3,1⟩,⟨3,1⟩,⟨1,0⟩,⟨0,0⟩]]⟩

public theorem case16n9ok :
    case16n9data.check series5 case16n9load case16n9labels=true := by decide +kernel

public theorem case16n9no (o : series5.Valid ι F) (h : Geometry (series5.t.val ι) F) :
    ¬NodeP F (values ι case16n9load) case16n9labels :=
  StepP.reject o h case16n9ok ⟨(ContinuesP.of_child (by decide +kernel) (case16n10no o h)),⟨(ContinuesP.of_child (by decide +kernel) (case16n11no o h)),⟨(ContinuesP.of_child (by decide +kernel) (case16n16no o h)),trivial⟩⟩⟩

#print axioms case16n16ok
#print axioms case16n16no
#print axioms case16n15ok
#print axioms case16n15no
#print axioms case16n14ok
#print axioms case16n14no
#print axioms case16n13ok
#print axioms case16n13no
#print axioms case16n12ok
#print axioms case16n12no
#print axioms case16n11ok
#print axioms case16n11no
#print axioms case16n10ok
#print axioms case16n10no
#print axioms case16n9ok
#print axioms case16n9no

end Nano.Pivots
