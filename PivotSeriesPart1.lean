module

public import PivotSeriesBase
import all PivotSeriesBase

namespace Nano.Pivots
open Finset
set_option maxRecDepth 30000
set_option maxHeartbeats 60000000
variable {α : Type} [DecidableEq α] {F : Finset (Finset α)} {ι : ℕ}

public def case16n25q1 : SourceP := .link 20 [10,16,14,11,12,15,13] false
public def case16n25q5 : SourceP := .link 22 [4,14,9,8,15,5,13] false
public def case16n25q7 : SourceP := .link 23 [2,14,12,9,7,15,3] false
public def case16n25q13 : SourceP := .rule (.three (.old 1047552) (.old 984000) .latest)
public def case16n25q14 : SourceP := .rule (.triangle (.old 1047552) (.old 984000) .latest)
public def case16n25q17 : SourceP := .link 26 [14,15,13] false
public def case16n25q18 : SourceP := .link 26 [14,15,13] true
public def case16n25q20 : SourceP := .rule (.triangle (.old 1047552) (.old 582448) .latest)
public def case16n25q21 : SourceP := .rule (.outside (.old 1047552) (.old 582448) .latest)
public def case16n25q26 : SourceP := .link 27 [14,12,15] false
public def case16n25q27 : SourceP := .link 27 [14,12,15] true
public def case16n25q29 : SourceP := .rule (.triangle (.old 1047552) (.old 316044) .latest)
public def case16n25q36 : SourceP := .link 28 [11,12,13] true
public def case16n25q41 : SourceP := .link 29 [15,13] false
public def case16n25q42 : SourceP := .link 29 [15,13] true
public def case16n25q45 : SourceP := .rule (.triangle (.old 434601) .latest (.old 1047552))
public def case16n25q46 : SourceP := .rule (.triangle (.old 1047552) .latest (.old 434601))
public def case16n25q47 : SourceP := .link 30 [9,8] false
public def case16n25q48 : SourceP := .link 30 [9,8] true
public def case16n25q50 : SourceP := .rule (.triangle (.old 984000) (.old 582448) .latest)
public def case16n25q56 : SourceP := .link 31 [9,7] false
public def case16n25q57 : SourceP := .link 31 [9,7] true
public def case16n25q59 : SourceP := .rule (.triangle (.old 984000) (.old 316044) .latest)
public def case16n25q60 : SourceP := .rule (.outside (.old 984000) (.old 316044) .latest)
public def case16n25q68 : SourceP := .rule (.triangle (.old 984000) .latest (.old 145962))
public def case16n25q70 : SourceP := .link 32 [8,7] true
public def case16n25q71 : SourceP := .rule (.three (.old 984000) (.old 434601) .latest)
public def case16n25q83 : SourceP := .link 34 [9,5,13] false
public def case16n25q84 : SourceP := .link 34 [9,5,13] true
public def case16n25q86 : SourceP := .rule (.triangle (.old 582448) (.old 145962) .latest)
public def case16n25q87 : SourceP := .rule (.outside (.old 582448) (.old 145962) .latest)
public def case16n25q92 : SourceP := .link 35 [8,15,5,13] false
public def case16n25q96 : SourceP := .rule (.outside (.old 582448) (.old 434601) .latest)
public def case16n25q101 : SourceP := .link 36 [12,9,3] false
public def case16n25q105 : SourceP := .rule (.outside (.old 316044) (.old 145962) .latest)
public def case16n25q111 : SourceP := .link 37 [7,15,3] true
public def case16n25q120 : SourceP := .link 38 [5,13,3] true
public def case16n25q122 : SourceP := .rule (.triangle (.old 145962) (.old 434601) .latest)
public def case16n25q125 : SourceP := .rule (.four (.old 1047552) (.old 984000) (.old 582448) .latest)
public def case16n25q126 : SourceP := .rule (.four (.old 1047552) (.old 984000) (.old 316044) .latest)
public def case16n25q127 : SourceP := .rule (.four (.old 1047552) (.old 984000) (.old 145962) .latest)
public def case16n25q128 : SourceP := .rule (.four (.old 1047552) (.old 984000) (.old 434601) .latest)
public def case16n25q142 : SourceP := .rule (.four (.old 984000) (.old 145962) (.old 434601) .latest)
public def case16n25q148 : SourceP := .rule (.four (.old 316044) (.old 145962) (.old 434601) .latest)
public def case16n25q151 : SourceP := .rule (.fixed (.old 1047552) (.old 984000) (.old 582448) .latest (.excludeSize ⟨9,2⟩))
public def case16n25q152 : SourceP := .rule (.sumLower (.old 1047552) (.old 984000) (.old 582448) .latest)
public def case16n25q156 : SourceP := .rule (.fixed (.old 1047552) (.old 984000) (.old 316044) .latest (.excludeSize ⟨9,2⟩))
public def case16n25q158 : SourceP := .rule (.sumUpper (.old 1047552) (.old 984000) (.old 316044) .latest)
public def case16n25q197 : SourceP := .rule (.transfer (.old 1047552) (.old 582448) (.old 984000) (.old 145962) .latest .high)
public def case16n25q233 : SourceP := .rule (.incidenceEq (.old 1047552) (.old 582448) (.old 434601) .latest (.old 984000) 2)
public def case16n25q236 : SourceP := .rule (.incidenceEq (.old 1047552) (.old 582448) (.old 434601) .latest (.old 145962) 1)
public def case16n25q238 : SourceP := .rule (.incidenceEq (.old 1047552) (.old 582448) (.old 434601) .latest (.old 145962) 2)
public def case16n25q413 : SourceP := .rule (.transfer (.old 984000) (.old 582448) (.old 1047552) (.old 434601) .latest .high)
public def case16n25q447 : SourceP := .rule (.incidenceEq (.old 984000) (.old 582448) (.old 145962) .latest (.old 1047552) 2)
public def case16n25q481 : SourceP := .rule (.incidenceEq (.old 984000) (.old 316044) (.old 145962) .latest (.old 1047552) 2)
public def case16n25q771 : SourceP := .rule (.one (.old 316044) (.old 145962) (.old 434601) .latest)
public def case16n25q772 : SourceP := .rule (.transfer (.old 316044) (.old 145962) (.old 1047552) (.old 434601) .latest .high)
public def case16n25q800 : SourceP := .rule (.incidenceEq (.old 316044) (.old 145962) (.old 984000) .latest (.old 434601) 1)
public def case16n25q1061 : SourceP := .rule (.incidenceEq (.old 145962) .latest (.old 984000) (.old 316044) (.old 434601) 2)
public def case16n25q1117 : SourceP := .rule (.sumLower (.old 434601) .latest (.old 984000) (.old 145962))

public def case16n25load : List Ray := [⟨14,3⟩,⟨14,3⟩,⟨14,3⟩,⟨1,0⟩,⟨14,3⟩,⟨1,0⟩,⟨14,3⟩,⟨1,0⟩,⟨1,0⟩,⟨4,1⟩,⟨13,3⟩,⟨1,0⟩,⟨1,0⟩,⟨1,0⟩,⟨1,0⟩,⟨3,1⟩,⟨1,0⟩,⟨3,1⟩,⟨1,0⟩,⟨1,0⟩]
public def case16n25labels : List ℕ := [434601,145962,316044,582448,984000,1047552]
public def case16n25data : StepP :=
  ⟨[⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨3,1⟩,⟨1,0⟩,⟨1,0⟩],⟨0x2020000000000000c000000000000000202800000000000080880000000000001208000000000000a1200000000000002220000000000000c200000000000000018000000000000002800000000000000300000000000000a0000000000000003800000000000000d000000000000000e000000000000000a1a90000000000003a2a000000000000d28c000000000000e33000000000000103c0000000000001fc0000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001,41,131,0x716000800002000190900001f00231e00002600000a0000000028000000001a14000000000022001d180000000b0000001500000000000011000d000000000006001b000017001c0000000000000000000000000000000000000000100c000005240000002713000025000000000f00042100120000000e030000000200010000⟩,⟨⟨0x606060606060000000000000000000000000000000000000000,0x101010101010000000000000000000000000000000000000000⟩,⟨0x204030506060608020505040305050a0a0a0a0a0a0000000103010101010d0401010e010e010e0e0e,0x1000101010102000101010001010202020202020000000001000000000301000003000300030303⟩⟩,
  .showLower 16 ⟨1,0⟩ case16n25q13 (
  .showUpper 20 ⟨6,1⟩ case16n25q14 (
  .showUpper 21 ⟨6,1⟩ case16n25q14 (
  .showLower 29 ⟨3,1⟩ case16n25q45 (
  .showLower 32 ⟨1,0⟩ case16n25q71 (
  .showLower 15 ⟨2,1⟩ case16n25q42 (
  .split 9 ⟨3,1⟩ (
  .showUpper 30 ⟨4,1⟩ case16n25q48 (
  .showUpper 31 ⟨4,1⟩ case16n25q57 (
  .showUpper 24 ⟨7,1⟩ case16n25q68 (
  .showLower 28 ⟨2,0⟩ case16n25q127 (
  .showUpper 22 ⟨9,2⟩ case16n25q50 (
  .showUpper 23 ⟨9,2⟩ case16n25q59 (
  .showUpper 22 ⟨8,2⟩ case16n25q151 (
  .showUpper 23 ⟨8,2⟩ case16n25q156 (
  .showUpper 26 ⟨4,1⟩ case16n25q21 (
  .split 9 ⟨2,1⟩ (
  .showUpper 30 ⟨3,1⟩ case16n25q48 (
  .showLower 28 ⟨3,0⟩ case16n25q127 (
  .showUpper 22 ⟨7,2⟩ case16n25q125 (
  .showLower 11 ⟨1,0⟩ case16n25q36 (
  .showLower 12 ⟨1,0⟩ case16n25q36 (
  .showLower 13 ⟨1,0⟩ case16n25q36 (
  .showUpper 26 ⟨3,1⟩ case16n25q197 (
  .showUpper 15 ⟨2,1⟩ case16n25q1 (
  .showUpper 29 ⟨3,1⟩ case16n25q42 (
  .showUpper 22 ⟨6,2⟩ case16n25q125 (
  .showUpper 25 ⟨6,1⟩ case16n25q46 (
  .showLower 32 ⟨2,0⟩ case16n25q128 (
  .showUpper 35 ⟨3,1⟩ case16n25q96 (
  .clash case16n25q233)))))))))))))) (
  .split 15 ⟨2,1⟩ (
  .showLower 13 ⟨1,0⟩ case16n25q42 (
  .showUpper 29 ⟨3,1⟩ case16n25q42 (
  .showUpper 25 ⟨6,1⟩ case16n25q46 (
  .showLower 32 ⟨2,0⟩ case16n25q128 (
  .showUpper 36 ⟨4,1⟩ case16n25q772 (
  .showUpper 35 ⟨4,1⟩ case16n25q96 (
  .showLower 8 ⟨1,0⟩ case16n25q70 (
  .showLower 7 ⟨1,0⟩ case16n25q70 (
  .showUpper 5 ⟨0,0⟩ case16n25q92 (
  .showLower 30 ⟨4,1⟩ case16n25q47 (
  .showLower 22 ⟨8,2⟩ case16n25q413 (
  .showLower 26 ⟨4,1⟩ case16n25q125 (
  .showLower 14 ⟨1,0⟩ case16n25q18 (
  .split 12 ⟨0,0⟩ (
  .showUpper 27 ⟨3,1⟩ case16n25q27 (
  .showUpper 28 ⟨2,0⟩ case16n25q36 (
  .showUpper 23 ⟨7,2⟩ case16n25q126 (
  .showUpper 24 ⟨6,1⟩ case16n25q127 (
  .showLower 36 ⟨4,1⟩ case16n25q481 (
  .clash case16n25q772)))))) (
  .showUpper 3 ⟨0,0⟩ case16n25q7 (
  .showLower 23 ⟨8,2⟩ case16n25q7 (
  .showUpper 37 ⟨3,1⟩ case16n25q111 (
  .showUpper 38 ⟨1,0⟩ case16n25q120 (
  .clash case16n25q148))))))))))))))))))) (
  .split 13 ⟨0,0⟩ (
  .showUpper 28 ⟨2,0⟩ case16n25q36 (
  .showUpper 29 ⟨3,1⟩ case16n25q42 (
  .showUpper 24 ⟨6,1⟩ case16n25q127 (
  .showLower 34 ⟨4,1⟩ case16n25q447 (
  .showUpper 25 ⟨6,1⟩ case16n25q46 (
  .showLower 32 ⟨2,0⟩ case16n25q128 (
  .showLower 5 ⟨1,0⟩ case16n25q84 (
  .showUpper 35 ⟨4,1⟩ case16n25q96 (
  .showLower 8 ⟨1,0⟩ case16n25q70 (
  .clash case16n25q92)))))))))) (
  .showUpper 14 ⟨0,0⟩ case16n25q17 (
  .showLower 29 ⟨4,1⟩ case16n25q41 (
  .split 12 ⟨0,0⟩ (
  .showUpper 27 ⟨3,1⟩ case16n25q27 (
  .showUpper 28 ⟨2,0⟩ case16n25q36 (
  .showUpper 23 ⟨7,2⟩ case16n25q126 (
  .showUpper 24 ⟨6,1⟩ case16n25q127 (
  .showLower 36 ⟨4,1⟩ case16n25q481 (
  .showUpper 25 ⟨6,1⟩ case16n25q771 (
  .showUpper 35 ⟨4,1⟩ case16n25q96 (
  .showUpper 32 ⟨1,0⟩ case16n25q233 (
  .showUpper 38 ⟨1,0⟩ case16n25q238 (
  .clash case16n25q1117)))))))))) (
  .showUpper 11 ⟨0,0⟩ case16n25q1 (
  .showUpper 28 ⟨2,0⟩ case16n25q36 (
  .showUpper 24 ⟨6,1⟩ case16n25q127 (
  .showUpper 34 ⟨4,1⟩ case16n25q87 (
  .showUpper 36 ⟨4,1⟩ case16n25q105 (
  .showUpper 5 ⟨0,0⟩ case16n25q83 (
  .showUpper 3 ⟨0,0⟩ case16n25q101 (
  .showUpper 38 ⟨1,0⟩ case16n25q120 (
  .showUpper 25 ⟨6,1⟩ case16n25q122 (
  .showLower 32 ⟨2,0⟩ case16n25q142 (
  .showUpper 35 ⟨4,1⟩ case16n25q96 (
  .clash case16n25q233))))))))))))))))))))))))))) (
  .split 15 ⟨2,1⟩ (
  .showUpper 26 ⟨4,1⟩ case16n25q18 (
  .showUpper 29 ⟨3,1⟩ case16n25q42 (
  .showUpper 22 ⟨9,2⟩ case16n25q20 (
  .showLower 32 ⟨2,0⟩ case16n25q128 (
  .showUpper 30 ⟨4,1⟩ case16n25q413 (
  .showLower 8 ⟨1,0⟩ case16n25q70 (
  .clash case16n25q47))))))) (
  .split 13 ⟨0,0⟩ (
  .showUpper 26 ⟨4,1⟩ case16n25q18 (
  .showUpper 29 ⟨3,1⟩ case16n25q42 (
  .showUpper 22 ⟨9,2⟩ case16n25q20 (
  .showLower 32 ⟨2,0⟩ case16n25q128 (
  .showUpper 30 ⟨4,1⟩ case16n25q413 (
  .showLower 8 ⟨1,0⟩ case16n25q70 (
  .clash case16n25q47))))))) (
  .showLower 29 ⟨4,1⟩ case16n25q41 (
  .split 12 ⟨0,0⟩ (
  .showUpper 27 ⟨4,1⟩ case16n25q27 (
  .showUpper 23 ⟨9,2⟩ case16n25q29 (
  .showUpper 23 ⟨8,2⟩ case16n25q156 (
  .showUpper 31 ⟨4,1⟩ case16n25q60 (
  .showUpper 7 ⟨0,0⟩ case16n25q56 (
  .showUpper 25 ⟨6,1⟩ case16n25q800 (
  .showLower 8 ⟨1,0⟩ case16n25q70 (
  .showUpper 35 ⟨5,1⟩ case16n25q96 (
  .showLower 22 ⟨9,2⟩ case16n25q5 (
  .showUpper 5 ⟨0,0⟩ case16n25q92 (
  .showLower 22 ⟨10,2⟩ case16n25q151 (
  .showLower 26 ⟨5,1⟩ case16n25q152 (
  .showUpper 34 ⟨5,1⟩ case16n25q84 (
  .showUpper 24 ⟨6,1⟩ case16n25q86 (
  .showLower 14 ⟨1,0⟩ case16n25q18 (
  .showLower 38 ⟨2,0⟩ case16n25q1061 (
  .showUpper 3 ⟨0,0⟩ case16n25q7 (
  .clash case16n25q120)))))))))))))))))) (
  .showUpper 14 ⟨0,0⟩ case16n25q1 (
  .showLower 27 ⟨4,1⟩ case16n25q26 (
  .showUpper 27 ⟨4,1⟩ case16n25q27 (
  .showLower 36 ⟨5,1⟩ case16n25q101 (
  .showUpper 26 ⟨4,1⟩ case16n25q18 (
  .showUpper 23 ⟨9,2⟩ case16n25q29 (
  .showUpper 23 ⟨8,2⟩ case16n25q156 (
  .showUpper 31 ⟨4,1⟩ case16n25q158 (
  .showUpper 22 ⟨9,2⟩ case16n25q20 (
  .showLower 24 ⟨7,1⟩ case16n25q105 (
  .showUpper 25 ⟨6,1⟩ case16n25q800 (
  .showLower 35 ⟨5,1⟩ case16n25q236 (
  .showLower 22 ⟨9,2⟩ case16n25q96 (
  .clash case16n25q151)))))))))))))))))))))))),
  []⟩

public theorem case16n25ok :
    case16n25data.check series5 case16n25load case16n25labels=true := by decide +kernel

public theorem case16n25no (o : series5.Valid ι F) (h : Geometry (series5.t.val ι) F) :
    ¬NodeP F (values ι case16n25load) case16n25labels :=
  StepP.reject o h case16n25ok trivial

public def case16n24q3 : SourceP := .link 24 [8,19,12,9,10,22,21,11,20] false
public def case16n24q13 : SourceP := .link 29 [0,22,21,16,15,11,20,5] false
public def case16n24q16 : SourceP := .link 30 [19,22,21,20] true
public def case16n24q25 : SourceP := .link 31 [22,16] true
public def case16n24q26 : SourceP := .rule (.three (.old 8380416) (.old 4659392) .latest)
public def case16n24q27 : SourceP := .rule (.triangle (.old 8380416) (.old 4659392) .latest)
public def case16n24q31 : SourceP := .link 32 [21,15] true
public def case16n24q32 : SourceP := .rule (.three (.old 8380416) (.old 2528304) .latest)
public def case16n24q47 : SourceP := .rule (.triangle (.old 1445546) .latest (.old 8380416))
public def case16n24q48 : SourceP := .rule (.triangle (.old 8380416) .latest (.old 1445546))
public def case16n24q50 : SourceP := .link 34 [22,21,16,15,20] true
public def case16n24q55 : SourceP := .rule (.triangle (.old 8380416) .latest (.old 7702561))
public def case16n24q57 : SourceP := .link 35 [12,22,11] false
public def case16n24q58 : SourceP := .link 35 [12,22,11] true
public def case16n24q61 : SourceP := .rule (.outside (.old 7872256) (.old 4659392) .latest)
public def case16n24q66 : SourceP := .link 36 [12,10,21] false
public def case16n24q67 : SourceP := .link 36 [12,10,21] true
public def case16n24q70 : SourceP := .rule (.outside (.old 7872256) (.old 2528304) .latest)
public def case16n24q75 : SourceP := .link 37 [12,20] false
public def case16n24q76 : SourceP := .link 37 [12,20] true
public def case16n24q84 : SourceP := .link 38 [9,10,11,20] true
public def case16n24q92 : SourceP := .link 39 [22,21,11,20] false
public def case16n24q93 : SourceP := .link 39 [22,21,11,20] true
public def case16n24q96 : SourceP := .rule (.outside (.old 7872256) (.old 7702561) .latest)
public def case16n24q103 : SourceP := .rule (.triangle (.old 2528304) .latest (.old 4659392))
public def case16n24q104 : SourceP := .rule (.triangle (.old 4659392) .latest (.old 2528304))
public def case16n24q105 : SourceP := .link 40 [12,7,16] false
public def case16n24q109 : SourceP := .rule (.outside (.old 4659392) (.old 1167532) .latest)
public def case16n24q115 : SourceP := .link 41 [7,11] true
public def case16n24q116 : SourceP := .rule (.three (.old 4659392) (.old 1445546) .latest)
public def case16n24q121 : SourceP := .link 42 [22,16,11] true
public def case16n24q123 : SourceP := .rule (.triangle (.old 4659392) (.old 7702561) .latest)
public def case16n24q127 : SourceP := .link 43 [12,15,5] true
public def case16n24q136 : SourceP := .link 44 [10,5] true
public def case16n24q137 : SourceP := .rule (.three (.old 2528304) (.old 1445546) .latest)
public def case16n24q142 : SourceP := .link 45 [21,15,5] true
public def case16n24q144 : SourceP := .rule (.triangle (.old 2528304) (.old 7702561) .latest)
public def case16n24q165 : SourceP := .link 48 [11,20,5] false
public def case16n24q166 : SourceP := .link 48 [11,20,5] true
public def case16n24q171 : SourceP := .rule (.triangle (.old 1445546) .latest (.old 7702561))
public def case16n24q174 : SourceP := .rule (.four (.old 8380416) (.old 7872256) (.old 2528304) .latest)
public def case16n24q177 : SourceP := .link 49 [22,21,20] false
public def case16n24q180 : SourceP := .rule (.four (.old 8380416) (.old 4659392) (.old 2528304) .latest)
public def case16n24q182 : SourceP := .rule (.four (.old 8380416) (.old 4659392) (.old 1445546) .latest)
public def case16n24q185 : SourceP := .rule (.four (.old 8380416) (.old 2528304) (.old 1445546) .latest)
public def case16n24q194 : SourceP := .rule (.four (.old 7872256) (.old 4659392) (.old 1445546) .latest)
public def case16n24q196 : SourceP := .link 51 [22,11] true
public def case16n24q203 : SourceP := .link 52 [11,20] false
public def case16n24q207 : SourceP := .rule (.four (.old 4659392) (.old 2528304) (.old 1445546) .latest)
public def case16n24q208 : SourceP := .rule (.four (.old 4659392) (.old 2528304) (.old 7702561) .latest)
public def case16n24q212 : SourceP := .rule (.four (.old 2528304) (.old 1167532) (.old 1445546) .latest)
public def case16n24q222 : SourceP := .rule (.transfer (.old 8380416) (.old 7872256) (.old 4659392) (.old 2528304) .latest .high)
public def case16n24q350 : SourceP := .rule (.fixed (.old 8380416) (.old 2528304) (.old 7872256) .latest (.excludeSize ⟨9,2⟩))
public def case16n24q354 : SourceP := .rule (.transfer (.old 8380416) (.old 2528304) (.old 7872256) .latest (.old 1445546) .high)
public def case16n24q586 : SourceP := .rule (.incidenceEq (.old 8380416) .latest (.old 7872256) (.old 7702561) (.old 4659392) 2)
public def case16n24q659 : SourceP := .rule (.transfer (.old 7872256) (.old 4659392) (.old 8380416) (.old 1445546) .latest .high)
public def case16n24q692 : SourceP := .rule (.incidenceEq (.old 7872256) (.old 4659392) (.old 2528304) .latest (.old 1445546) 2)
public def case16n24q704 : SourceP := .rule (.incidenceEq (.old 7872256) (.old 4659392) (.old 1167532) .latest (.old 1445546) 5)
public def case16n24q729 : SourceP := .rule (.transfer (.old 7872256) (.old 2528304) (.old 8380416) (.old 1445546) .latest .high)
public def case16n24q738 : SourceP := .rule (.transfer (.old 7872256) (.old 2528304) (.old 1445546) (.old 7702561) .latest .high)
public def case16n24q826 : SourceP := .rule (.transfer (.old 7872256) (.old 1445546) (.old 4659392) (.old 2528304) .latest .high)
public def case16n24q881 : SourceP := .rule (.incidenceEq (.old 7872256) (.old 1445546) (.old 7702561) .latest (.old 4659392) 5)
public def case16n24q1164 : SourceP := .rule (.transfer (.old 4659392) (.old 1167532) (.old 1445546) (.old 7702561) .latest .high)
public def case16n24q1201 : SourceP := .rule (.incidenceEq (.old 4659392) (.old 1167532) (.old 7872256) .latest (.old 1445546) 5)
public def case16n24q1251 : SourceP := .rule (.fixed (.old 4659392) (.old 1445546) (.old 7872256) .latest (.excludeSize ⟨9,2⟩))
public def case16n24q1561 : SourceP := .rule (.incidenceEq (.old 2528304) (.old 1167532) (.old 7872256) .latest (.old 1445546) 5)
public def case16n24q1603 : SourceP := .rule (.fixed (.old 2528304) (.old 1445546) (.old 1167532) .latest (.excludeSize ⟨9,2⟩))
public def case16n24q1610 : SourceP := .rule (.incidenceEq (.old 2528304) (.old 1445546) (.old 8380416) (.old 4659392) .latest 2)
public def case16n24q1873 : SourceP := .rule (.transfer (.old 1167532) (.old 1445546) (.old 4659392) (.old 2528304) .latest .high)

public def case16n24load : List Ray := [⟨14,3⟩,⟨13,3⟩,⟨13,3⟩,⟨1,0⟩,⟨14,3⟩,⟨1,0⟩,⟨14,3⟩,⟨1,0⟩,⟨13,3⟩,⟨1,0⟩,⟨1,0⟩,⟨1,0⟩,⟨4,1⟩,⟨13,3⟩,⟨1,0⟩,⟨1,0⟩,⟨1,0⟩,⟨1,0⟩,⟨3,1⟩,⟨1,0⟩,⟨3,1⟩,⟨1,0⟩,⟨1,0⟩]
public def case16n24labels : List ℕ := [7702561,1445546,1167532,2528304,4659392,7872256,8380416]
public def case16n24data : StepP :=
  ⟨[⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨3,1⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩],⟨0x100020000000000000802000000000001008000000000000400800000000000011800000000000007000000000000000100820000000000011802000000000001000a800000000002080200000000000000420000000000000902000000000004108000000000000000880000000000001108000000000007008000000000000100e000000000000101000000000000020140000000000004018000000000000718000000000000011c00000000000002080000000000000410000000000000078000000000000007188210000000000100eaa000000000011d0ac000000000020943000000000004118c00000000000781f00000000000079e00000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001,55,243,0x253500000000002900000033000000000000000000003100000026000000000c000f00002b0000002e0000002f0023000012000000000000000000000000000000000d0000001000300000003200001b00000000002a000000000000000000000000001c000013003400000000000007000000160000000000000000000000001e0000000022000b0e0000000000000011000000001a00000000002c00000000242700000000000000000019000000063615000000002d000000000a001f000000000000000000000000000000001705140000180009200021000000280000040000080000000003000000020001001d⟩,⟨⟨0x60606060606060000000000000000000000000000000000000000000000,0x10101010101010000000000000000000000000000000000000000000000⟩,⟨0x40204020505050606030205030205060606050507060202060a0a0a0a0a0a0a0101030100000101010d030101010d010e010e010d0d0e,0x1000100010101010100000100000101010201010101000001020202020202020000010000000000000301000000030003000300030303⟩⟩,
  .showLower 31 ⟨1,0⟩ case16n24q26 (
  .showUpper 23 ⟨7,1⟩ case16n24q27 (
  .showLower 32 ⟨1,0⟩ case16n24q32 (
  .showLower 20 ⟨2,1⟩ case16n24q47 (
  .showUpper 28 ⟨7,1⟩ case16n24q48 (
  .showLower 12 ⟨3,1⟩ case16n24q103 (
  .showUpper 25 ⟨6,1⟩ case16n24q103 (
  .showUpper 26 ⟨6,1⟩ case16n24q104 (
  .showLower 41 ⟨1,0⟩ case16n24q116 (
  .showUpper 29 ⟨8,1⟩ case16n24q123 (
  .showLower 44 ⟨1,0⟩ case16n24q137 (
  .showUpper 30 ⟨5,1⟩ case16n24q222 (
  .showUpper 38 ⟨5,1⟩ case16n24q826 (
  .showUpper 46 ⟨5,1⟩ case16n24q1873 (
  .showLower 37 ⟨5,2⟩ case16n24q75 (
  .split 20 ⟨2,1⟩ (
  .showUpper 37 ⟨5,2⟩ case16n24q76 (
  .showUpper 48 ⟨4,1⟩ case16n24q166 (
  .showUpper 29 ⟨7,1⟩ case16n24q171 (
  .split 21 ⟨0,0⟩ (
  .showUpper 30 ⟨4,1⟩ case16n24q16 (
  .showLower 15 ⟨1,0⟩ case16n24q31 (
  .showUpper 32 ⟨1,0⟩ case16n24q31 (
  .showUpper 34 ⟨5,1⟩ case16n24q50 (
  .showUpper 36 ⟨4,1⟩ case16n24q67 (
  .showUpper 24 ⟨8,2⟩ case16n24q174 (
  .showLower 31 ⟨2,0⟩ case16n24q180 (
  .showLower 44 ⟨2,0⟩ case16n24q185 (
  .showUpper 29 ⟨6,1⟩ case16n24q55 (
  .showLower 36 ⟨4,1⟩ case16n24q692 (
  .showLower 24 ⟨8,2⟩ case16n24q729 (
  .showLower 22 ⟨1,0⟩ case16n24q25 (
  .showLower 16 ⟨1,0⟩ case16n24q25 (
  .showLower 10 ⟨1,0⟩ case16n24q136 (
  .showLower 5 ⟨1,0⟩ case16n24q136 (
  .showUpper 11 ⟨0,0⟩ case16n24q13 (
  .showLower 30 ⟨4,1⟩ case16n24q174 (
  .showLower 38 ⟨4,1⟩ case16n24q354 (
  .showLower 19 ⟨1,0⟩ case16n24q16 (
  .showLower 9 ⟨1,0⟩ case16n24q84 (
  .clash case16n24q3))))))))))))))))))))) (
  .split 16 ⟨0,0⟩ (
  .showLower 22 ⟨1,0⟩ case16n24q25 (
  .showUpper 31 ⟨1,0⟩ case16n24q25 (
  .showLower 41 ⟨2,0⟩ case16n24q182 (
  .showLower 11 ⟨1,0⟩ case16n24q115 (
  .showLower 35 ⟨5,1⟩ case16n24q57 (
  .showUpper 24 ⟨9,2⟩ case16n24q1201 (
  .clash case16n24q659))))))) (
  .split 11 ⟨0,0⟩ (
  .showLower 7 ⟨1,0⟩ case16n24q115 (
  .showUpper 48 ⟨3,1⟩ case16n24q166 (
  .showLower 40 ⟨5,1⟩ case16n24q105 (
  .showUpper 27 ⟨9,2⟩ case16n24q704 (
  .clash case16n24q1164))))) (
  .split 5 ⟨0,0⟩ (
  .showLower 10 ⟨1,0⟩ case16n24q136 (
  .showUpper 48 ⟨3,1⟩ case16n24q166 (
  .showLower 36 ⟨5,1⟩ case16n24q66 (
  .showUpper 24 ⟨9,2⟩ case16n24q1561 (
  .clash case16n24q738))))) (
  .split 22 ⟨0,0⟩ (
  .showUpper 31 ⟨1,0⟩ case16n24q25 (
  .showUpper 34 ⟨5,1⟩ case16n24q50 (
  .showLower 32 ⟨2,0⟩ case16n24q180 (
  .showUpper 29 ⟨6,1⟩ case16n24q55 (
  .showLower 15 ⟨1,0⟩ case16n24q31 (
  .clash case16n24q13)))))) (
  .showUpper 15 ⟨0,0⟩ case16n24q13 (
  .showLower 29 ⟨7,1⟩ case16n24q13 (
  .showUpper 34 ⟨5,1⟩ case16n24q50 (
  .clash case16n24q55)))))))))))) (
  .split 21 ⟨0,0⟩ (
  .showLower 15 ⟨1,0⟩ case16n24q31 (
  .showUpper 32 ⟨1,0⟩ case16n24q31 (
  .showUpper 36 ⟨4,1⟩ case16n24q67 (
  .showUpper 45 ⟨2,0⟩ case16n24q142 (
  .showUpper 24 ⟨9,2⟩ case16n24q174 (
  .showUpper 24 ⟨8,2⟩ case16n24q350 (
  .showLower 31 ⟨2,0⟩ case16n24q180 (
  .showUpper 35 ⟨4,1⟩ case16n24q61 (
  .showLower 22 ⟨1,0⟩ case16n24q25 (
  .showLower 16 ⟨1,0⟩ case16n24q25 (
  .showLower 44 ⟨2,0⟩ case16n24q1610 (
  .showUpper 11 ⟨0,0⟩ case16n24q57 (
  .showLower 5 ⟨1,0⟩ case16n24q136 (
  .showLower 29 ⟨7,1⟩ case16n24q13 (
  .showUpper 42 ⟨2,0⟩ case16n24q121 (
  .clash case16n24q208)))))))))))))))) (
  .split 16 ⟨0,0⟩ (
  .showLower 22 ⟨1,0⟩ case16n24q25 (
  .showUpper 31 ⟨1,0⟩ case16n24q25 (
  .showUpper 42 ⟨2,0⟩ case16n24q121 (
  .showLower 49 ⟨5,1⟩ case16n24q177 (
  .showUpper 23 ⟨6,1⟩ case16n24q27 (
  .showLower 32 ⟨2,0⟩ case16n24q180 (
  .showLower 39 ⟨6,1⟩ case16n24q586 (
  .showUpper 29 ⟨7,1⟩ case16n24q123 (
  .showLower 29 ⟨7,1⟩ case16n24q96 (
  .showLower 15 ⟨1,0⟩ case16n24q31 (
  .showLower 11 ⟨1,0⟩ case16n24q93 (
  .showUpper 5 ⟨0,0⟩ case16n24q13 (
  .showUpper 45 ⟨2,0⟩ case16n24q142 (
  .clash case16n24q208)))))))))))))) (
  .split 11 ⟨0,0⟩ (
  .showUpper 35 ⟨4,1⟩ case16n24q58 (
  .showUpper 41 ⟨1,0⟩ case16n24q115 (
  .showUpper 24 ⟨9,2⟩ case16n24q194 (
  .showUpper 24 ⟨8,2⟩ case16n24q1251 (
  .showLower 44 ⟨2,0⟩ case16n24q207 (
  .showUpper 36 ⟨4,1⟩ case16n24q70 (
  .showLower 10 ⟨1,0⟩ case16n24q136 (
  .clash case16n24q66)))))))) (
  .showLower 39 ⟨5,1⟩ case16n24q92 (
  .showLower 52 ⟨4,1⟩ case16n24q203 (
  .split 5 ⟨0,0⟩ (
  .showUpper 43 ⟨4,1⟩ case16n24q127 (
  .showUpper 44 ⟨1,0⟩ case16n24q136 (
  .showUpper 27 ⟨9,2⟩ case16n24q212 (
  .showUpper 27 ⟨8,2⟩ case16n24q1603 (
  .showLower 41 ⟨2,0⟩ case16n24q207 (
  .showUpper 40 ⟨4,1⟩ case16n24q109 (
  .showLower 7 ⟨1,0⟩ case16n24q115 (
  .clash case16n24q105)))))))) (
  .showLower 48 ⟨5,1⟩ case16n24q165 (
  .split 22 ⟨0,0⟩ (
  .showUpper 31 ⟨1,0⟩ case16n24q25 (
  .showUpper 39 ⟨5,1⟩ case16n24q93 (
  .showUpper 51 ⟨1,0⟩ case16n24q196 (
  .showLower 32 ⟨2,0⟩ case16n24q180 (
  .showUpper 29 ⟨7,1⟩ case16n24q881 (
  .showLower 15 ⟨1,0⟩ case16n24q31 (
  .clash case16n24q13))))))) (
  .showUpper 15 ⟨0,0⟩ case16n24q13 (
  .showLower 29 ⟨8,1⟩ case16n24q13 (
  .showUpper 45 ⟨2,0⟩ case16n24q142 (
  .clash case16n24q144))))))))))))))))))))))))))),
  []⟩

public theorem case16n24ok :
    case16n24data.check series5 case16n24load case16n24labels=true := by decide +kernel

public theorem case16n24no (o : series5.Valid ι F) (h : Geometry (series5.t.val ι) F) :
    ¬NodeP F (values ι case16n24load) case16n24labels :=
  StepP.reject o h case16n24ok trivial

public def case16n23q9 : SourceP := .link 27 [2,14,12,3,5,16,15,20,7] false
public def case16n23q13 : SourceP := .link 29 [0,22,21,16,15,10,20,7] false
public def case16n23q25 : SourceP := .link 31 [22,16] true
public def case16n23q26 : SourceP := .rule (.three (.old 8380416) (.old 4659392) .latest)
public def case16n23q27 : SourceP := .rule (.triangle (.old 8380416) (.old 4659392) .latest)
public def case16n23q31 : SourceP := .link 32 [21,15] true
public def case16n23q32 : SourceP := .rule (.three (.old 8380416) (.old 2528304) .latest)
public def case16n23q33 : SourceP := .rule (.triangle (.old 8380416) (.old 2528304) .latest)
public def case16n23q37 : SourceP := .link 33 [14,16,15,20] true
public def case16n23q47 : SourceP := .rule (.triangle (.old 1445546) .latest (.old 8380416))
public def case16n23q48 : SourceP := .rule (.triangle (.old 8380416) .latest (.old 1445546))
public def case16n23q50 : SourceP := .link 34 [22,21,16,15,20] true
public def case16n23q55 : SourceP := .rule (.triangle (.old 8380416) .latest (.old 7701633))
public def case16n23q57 : SourceP := .link 35 [12,11,22] false
public def case16n23q58 : SourceP := .link 35 [12,11,22] true
public def case16n23q61 : SourceP := .rule (.outside (.old 7872256) (.old 4659392) .latest)
public def case16n23q66 : SourceP := .link 36 [12,21,10] false
public def case16n23q67 : SourceP := .link 36 [12,21,10] true
public def case16n23q70 : SourceP := .rule (.outside (.old 7872256) (.old 2528304) .latest)
public def case16n23q75 : SourceP := .link 37 [12,20] false
public def case16n23q76 : SourceP := .link 37 [12,20] true
public def case16n23q92 : SourceP := .link 39 [22,21,10,20] false
public def case16n23q93 : SourceP := .link 39 [22,21,10,20] true
public def case16n23q96 : SourceP := .rule (.outside (.old 7872256) (.old 7701633) .latest)
public def case16n23q103 : SourceP := .rule (.triangle (.old 2528304) .latest (.old 4659392))
public def case16n23q104 : SourceP := .rule (.triangle (.old 4659392) .latest (.old 2528304))
public def case16n23q105 : SourceP := .link 40 [12,16,7] false
public def case16n23q106 : SourceP := .link 40 [12,16,7] true
public def case16n23q115 : SourceP := .link 41 [11,7] true
public def case16n23q116 : SourceP := .rule (.three (.old 4659392) (.old 1445546) .latest)
public def case16n23q121 : SourceP := .link 42 [22,16,7] true
public def case16n23q123 : SourceP := .rule (.triangle (.old 4659392) (.old 7701633) .latest)
public def case16n23q126 : SourceP := .link 43 [12,5,15] false
public def case16n23q127 : SourceP := .link 43 [12,5,15] true
public def case16n23q130 : SourceP := .rule (.outside (.old 2528304) (.old 1167532) .latest)
public def case16n23q136 : SourceP := .link 44 [5,10] true
public def case16n23q137 : SourceP := .rule (.three (.old 2528304) (.old 1445546) .latest)
public def case16n23q142 : SourceP := .link 45 [21,15,10] true
public def case16n23q144 : SourceP := .rule (.triangle (.old 2528304) (.old 7701633) .latest)
public def case16n23q148 : SourceP := .link 46 [3,5,20,7] true
public def case16n23q165 : SourceP := .link 48 [10,20,7] false
public def case16n23q166 : SourceP := .link 48 [10,20,7] true
public def case16n23q171 : SourceP := .rule (.triangle (.old 1445546) .latest (.old 7701633))
public def case16n23q173 : SourceP := .rule (.four (.old 8380416) (.old 7872256) (.old 4659392) .latest)
public def case16n23q177 : SourceP := .link 49 [22,21,20] false
public def case16n23q180 : SourceP := .rule (.four (.old 8380416) (.old 4659392) (.old 2528304) .latest)
public def case16n23q182 : SourceP := .rule (.four (.old 8380416) (.old 4659392) (.old 1445546) .latest)
public def case16n23q184 : SourceP := .rule (.four (.old 8380416) (.old 2528304) (.old 1167532) .latest)
public def case16n23q185 : SourceP := .rule (.four (.old 8380416) (.old 2528304) (.old 1445546) .latest)
public def case16n23q197 : SourceP := .rule (.four (.old 7872256) (.old 2528304) (.old 1445546) .latest)
public def case16n23q199 : SourceP := .link 51 [21,10] true
public def case16n23q203 : SourceP := .link 52 [10,20] false
public def case16n23q207 : SourceP := .rule (.four (.old 4659392) (.old 2528304) (.old 1445546) .latest)
public def case16n23q208 : SourceP := .rule (.four (.old 4659392) (.old 2528304) (.old 7701633) .latest)
public def case16n23q209 : SourceP := .rule (.four (.old 4659392) (.old 1167532) (.old 1445546) .latest)
public def case16n23q222 : SourceP := .rule (.transfer (.old 8380416) (.old 7872256) (.old 4659392) (.old 2528304) .latest .high)
public def case16n23q285 : SourceP := .rule (.fixed (.old 8380416) (.old 4659392) (.old 7872256) .latest (.excludeSize ⟨9,2⟩))
public def case16n23q361 : SourceP := .rule (.transfer (.old 8380416) (.old 2528304) (.old 1167532) .latest (.old 1445546) .high)
public def case16n23q588 : SourceP := .rule (.incidenceEq (.old 8380416) .latest (.old 7872256) (.old 7701633) (.old 2528304) 2)
public def case16n23q669 : SourceP := .rule (.transfer (.old 7872256) (.old 4659392) (.old 1445546) (.old 7701633) .latest .high)
public def case16n23q719 : SourceP := .rule (.incidenceEq (.old 7872256) (.old 4659392) (.old 1167532) .latest (.old 8380416) 5)
public def case16n23q803 : SourceP := .rule (.incidenceEq (.old 7872256) (.old 2528304) (.old 1167532) .latest (.old 1445546) 5)
public def case16n23q826 : SourceP := .rule (.transfer (.old 7872256) (.old 1445546) (.old 4659392) (.old 2528304) .latest .high)
public def case16n23q886 : SourceP := .rule (.incidenceEq (.old 7872256) (.old 1445546) (.old 7701633) .latest (.old 2528304) 5)
public def case16n23q1155 : SourceP := .rule (.transfer (.old 4659392) (.old 1167532) (.old 8380416) (.old 1445546) .latest .high)
public def case16n23q1187 : SourceP := .rule (.incidenceEq (.old 4659392) (.old 1167532) (.old 7872256) .latest (.old 1445546) 5)
public def case16n23q1197 : SourceP := .rule (.incidenceEq (.old 4659392) (.old 1167532) (.old 2528304) .latest (.old 1445546) 2)
public def case16n23q1229 : SourceP := .rule (.fixed (.old 4659392) (.old 1445546) (.old 1167532) .latest (.excludeSize ⟨9,2⟩))
public def case16n23q1236 : SourceP := .rule (.incidenceEq (.old 4659392) (.old 1445546) (.old 8380416) (.old 2528304) .latest 2)
public def case16n23q1501 : SourceP := .rule (.transfer (.old 2528304) (.old 1167532) (.old 8380416) (.old 1445546) .latest .high)
public def case16n23q1509 : SourceP := .rule (.transfer (.old 2528304) (.old 1167532) (.old 1445546) (.old 7701633) .latest .high)
public def case16n23q1596 : SourceP := .rule (.fixed (.old 2528304) (.old 1445546) (.old 7872256) .latest (.excludeSize ⟨9,2⟩))
public def case16n23q1873 : SourceP := .rule (.transfer (.old 1167532) (.old 1445546) (.old 4659392) (.old 2528304) .latest .high)

public def case16n23load : List Ray := [⟨14,3⟩,⟨13,3⟩,⟨13,3⟩,⟨1,0⟩,⟨14,3⟩,⟨1,0⟩,⟨14,3⟩,⟨1,0⟩,⟨13,3⟩,⟨1,0⟩,⟨1,0⟩,⟨1,0⟩,⟨4,1⟩,⟨13,3⟩,⟨1,0⟩,⟨1,0⟩,⟨1,0⟩,⟨1,0⟩,⟨3,1⟩,⟨1,0⟩,⟨3,1⟩,⟨1,0⟩,⟨1,0⟩]
public def case16n23labels : List ℕ := [7701633,1445546,1167532,2528304,4659392,7872256,8380416]
public def case16n23data : StepP :=
  ⟨[⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨3,1⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩],⟨0x100080000000000001008000000000001004000000000000200400000000000011800000000000007000000000000000100480000000000011808000000000001000a800000000002084000000000000000420000000000000902000000000004100800000000000000880000000000001108000000000007004000000000000100e000000000000101000000000000020140000000000004018000000000000718000000000000011c00000000000002080000000000000410000000000000078000000000000007184810000000000100eaa000000000011d0ac000000000020943000000000004118c00000000000781f00000000000079e00000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001,55,309,0x2e000000000000000000000000000020000000000000000000000000001500001f000000001e00003600000000000000000000080000000000000000160000000000000000000034280000000000000000000013000000000025000000000000230000001a0000000900000000000000000b00000000002100001c00000032000000000000000018000000170000000000000000000d0035000000000000000000002400270000001400000000000000001b2c0700002b0000190000000000000000001200000000000000000000000000000a00002a000000000022000000000000002d0c000000000000000000000000330006000000000000001130000000000000000031000000000000000000000000000500000010000000000000000000000004260f2900000000030e001d020001002f⟩,⟨⟨0x60606060606060000000000000000000000000000000000000000000000,0x10101010101010000000000000000000000000000000000000000000000⟩,⟨0x40204020505050606030205030205060606050507060202060a0a0a0a0a0a0a0101030100000101010d030101010d010e010e010d0d0e,0x1000100010101010100000100000101010201010101000001020202020202020000010000000000000301000000030003000300030303⟩⟩,
  .showLower 31 ⟨1,0⟩ case16n23q26 (
  .showUpper 23 ⟨7,1⟩ case16n23q27 (
  .showLower 32 ⟨1,0⟩ case16n23q32 (
  .showLower 20 ⟨2,1⟩ case16n23q47 (
  .showUpper 28 ⟨7,1⟩ case16n23q48 (
  .showLower 12 ⟨3,1⟩ case16n23q103 (
  .showUpper 25 ⟨6,1⟩ case16n23q103 (
  .showUpper 26 ⟨6,1⟩ case16n23q104 (
  .showLower 41 ⟨1,0⟩ case16n23q116 (
  .showUpper 29 ⟨8,1⟩ case16n23q123 (
  .showLower 44 ⟨1,0⟩ case16n23q137 (
  .showUpper 30 ⟨5,1⟩ case16n23q222 (
  .showUpper 38 ⟨5,1⟩ case16n23q826 (
  .showUpper 46 ⟨5,1⟩ case16n23q1873 (
  .showLower 37 ⟨5,2⟩ case16n23q75 (
  .split 20 ⟨2,1⟩ (
  .showUpper 37 ⟨5,2⟩ case16n23q76 (
  .showUpper 48 ⟨4,1⟩ case16n23q166 (
  .showUpper 29 ⟨7,1⟩ case16n23q171 (
  .split 22 ⟨0,0⟩ (
  .showLower 16 ⟨1,0⟩ case16n23q25 (
  .showUpper 31 ⟨1,0⟩ case16n23q25 (
  .showLower 41 ⟨2,0⟩ case16n23q182 (
  .showLower 7 ⟨1,0⟩ case16n23q115 (
  .showLower 40 ⟨5,1⟩ case16n23q105 (
  .showUpper 27 ⟨9,2⟩ case16n23q719 (
  .clash case16n23q1155))))))) (
  .split 15 ⟨0,0⟩ (
  .showLower 21 ⟨1,0⟩ case16n23q31 (
  .showUpper 32 ⟨1,0⟩ case16n23q31 (
  .showUpper 33 ⟨4,1⟩ case16n23q37 (
  .showUpper 34 ⟨5,1⟩ case16n23q50 (
  .showUpper 43 ⟨4,1⟩ case16n23q127 (
  .showUpper 27 ⟨8,2⟩ case16n23q184 (
  .showLower 31 ⟨2,0⟩ case16n23q180 (
  .showLower 44 ⟨2,0⟩ case16n23q185 (
  .showUpper 29 ⟨6,1⟩ case16n23q55 (
  .showLower 43 ⟨4,1⟩ case16n23q1197 (
  .showLower 27 ⟨8,2⟩ case16n23q1501 (
  .showLower 16 ⟨1,0⟩ case16n23q25 (
  .showLower 5 ⟨1,0⟩ case16n23q136 (
  .showLower 10 ⟨1,0⟩ case16n23q136 (
  .showLower 33 ⟨4,1⟩ case16n23q184 (
  .showUpper 7 ⟨0,0⟩ case16n23q13 (
  .showLower 46 ⟨4,1⟩ case16n23q361 (
  .showLower 3 ⟨1,0⟩ case16n23q148 (
  .showLower 14 ⟨1,0⟩ case16n23q37 (
  .clash case16n23q9)))))))))))))))))))) (
  .split 10 ⟨0,0⟩ (
  .showLower 5 ⟨1,0⟩ case16n23q136 (
  .showUpper 48 ⟨3,1⟩ case16n23q166 (
  .showLower 43 ⟨5,1⟩ case16n23q126 (
  .showUpper 27 ⟨9,2⟩ case16n23q803 (
  .clash case16n23q1509))))) (
  .split 7 ⟨0,0⟩ (
  .showLower 11 ⟨1,0⟩ case16n23q115 (
  .showUpper 48 ⟨3,1⟩ case16n23q166 (
  .showLower 35 ⟨5,1⟩ case16n23q57 (
  .showUpper 24 ⟨9,2⟩ case16n23q1187 (
  .clash case16n23q669))))) (
  .split 21 ⟨0,0⟩ (
  .showUpper 32 ⟨1,0⟩ case16n23q31 (
  .showUpper 34 ⟨5,1⟩ case16n23q50 (
  .showLower 31 ⟨2,0⟩ case16n23q180 (
  .showUpper 29 ⟨6,1⟩ case16n23q55 (
  .showLower 16 ⟨1,0⟩ case16n23q25 (
  .clash case16n23q13)))))) (
  .showUpper 16 ⟨0,0⟩ case16n23q13 (
  .showLower 29 ⟨7,1⟩ case16n23q13 (
  .showUpper 34 ⟨5,1⟩ case16n23q50 (
  .clash case16n23q55)))))))))))) (
  .split 22 ⟨0,0⟩ (
  .showLower 16 ⟨1,0⟩ case16n23q25 (
  .showUpper 31 ⟨1,0⟩ case16n23q25 (
  .showUpper 35 ⟨4,1⟩ case16n23q58 (
  .showUpper 42 ⟨2,0⟩ case16n23q121 (
  .showUpper 24 ⟨9,2⟩ case16n23q173 (
  .showUpper 24 ⟨8,2⟩ case16n23q285 (
  .showLower 32 ⟨2,0⟩ case16n23q180 (
  .showUpper 36 ⟨4,1⟩ case16n23q70 (
  .showLower 21 ⟨1,0⟩ case16n23q31 (
  .showLower 15 ⟨1,0⟩ case16n23q31 (
  .showLower 41 ⟨2,0⟩ case16n23q1236 (
  .showUpper 10 ⟨0,0⟩ case16n23q66 (
  .showLower 7 ⟨1,0⟩ case16n23q115 (
  .showLower 29 ⟨7,1⟩ case16n23q13 (
  .showUpper 45 ⟨2,0⟩ case16n23q142 (
  .clash case16n23q208)))))))))))))))) (
  .split 15 ⟨0,0⟩ (
  .showLower 21 ⟨1,0⟩ case16n23q31 (
  .showUpper 32 ⟨1,0⟩ case16n23q31 (
  .showUpper 45 ⟨2,0⟩ case16n23q142 (
  .showLower 49 ⟨5,1⟩ case16n23q177 (
  .showUpper 23 ⟨6,1⟩ case16n23q33 (
  .showLower 31 ⟨2,0⟩ case16n23q180 (
  .showLower 39 ⟨6,1⟩ case16n23q588 (
  .showUpper 29 ⟨7,1⟩ case16n23q144 (
  .showLower 29 ⟨7,1⟩ case16n23q96 (
  .showLower 16 ⟨1,0⟩ case16n23q25 (
  .showLower 10 ⟨1,0⟩ case16n23q93 (
  .showUpper 7 ⟨0,0⟩ case16n23q13 (
  .showUpper 42 ⟨2,0⟩ case16n23q121 (
  .clash case16n23q208)))))))))))))) (
  .split 10 ⟨0,0⟩ (
  .showUpper 36 ⟨4,1⟩ case16n23q67 (
  .showUpper 44 ⟨1,0⟩ case16n23q136 (
  .showUpper 24 ⟨9,2⟩ case16n23q197 (
  .showUpper 24 ⟨8,2⟩ case16n23q1596 (
  .showLower 41 ⟨2,0⟩ case16n23q207 (
  .showUpper 35 ⟨4,1⟩ case16n23q61 (
  .showLower 11 ⟨1,0⟩ case16n23q115 (
  .clash case16n23q57)))))))) (
  .showLower 39 ⟨5,1⟩ case16n23q92 (
  .showLower 52 ⟨4,1⟩ case16n23q203 (
  .split 7 ⟨0,0⟩ (
  .showUpper 40 ⟨4,1⟩ case16n23q106 (
  .showUpper 41 ⟨1,0⟩ case16n23q115 (
  .showUpper 27 ⟨9,2⟩ case16n23q209 (
  .showUpper 27 ⟨8,2⟩ case16n23q1229 (
  .showLower 44 ⟨2,0⟩ case16n23q207 (
  .showUpper 43 ⟨4,1⟩ case16n23q130 (
  .showLower 5 ⟨1,0⟩ case16n23q136 (
  .clash case16n23q126)))))))) (
  .showLower 48 ⟨5,1⟩ case16n23q165 (
  .split 21 ⟨0,0⟩ (
  .showUpper 32 ⟨1,0⟩ case16n23q31 (
  .showUpper 39 ⟨5,1⟩ case16n23q93 (
  .showUpper 51 ⟨1,0⟩ case16n23q199 (
  .showLower 31 ⟨2,0⟩ case16n23q180 (
  .showUpper 29 ⟨7,1⟩ case16n23q886 (
  .showLower 16 ⟨1,0⟩ case16n23q25 (
  .clash case16n23q13))))))) (
  .showUpper 16 ⟨0,0⟩ case16n23q13 (
  .showLower 29 ⟨8,1⟩ case16n23q13 (
  .showUpper 42 ⟨2,0⟩ case16n23q121 (
  .clash case16n23q123))))))))))))))))))))))))))),
  []⟩

public theorem case16n23ok :
    case16n23data.check series5 case16n23load case16n23labels=true := by decide +kernel

public theorem case16n23no (o : series5.Valid ι F) (h : Geometry (series5.t.val ι) F) :
    ¬NodeP F (values ι case16n23load) case16n23labels :=
  StepP.reject o h case16n23ok trivial

public def case16n22q13 : SourceP := .link 29 [0,22,15,11,10,20,7,5] false
public def case16n22q25 : SourceP := .link 31 [16,22] true
public def case16n22q26 : SourceP := .rule (.three (.old 8380416) (.old 4659392) .latest)
public def case16n22q27 : SourceP := .rule (.triangle (.old 8380416) (.old 4659392) .latest)
public def case16n22q31 : SourceP := .link 32 [21,15] true
public def case16n22q32 : SourceP := .rule (.three (.old 8380416) (.old 2528304) .latest)
public def case16n22q47 : SourceP := .rule (.triangle (.old 1445546) .latest (.old 8380416))
public def case16n22q48 : SourceP := .rule (.triangle (.old 8380416) .latest (.old 1445546))
public def case16n22q49 : SourceP := .link 34 [22,15,20] false
public def case16n22q50 : SourceP := .link 34 [22,15,20] true
public def case16n22q55 : SourceP := .rule (.triangle (.old 8380416) .latest (.old 5541025))
public def case16n22q57 : SourceP := .link 35 [12,22,11] false
public def case16n22q58 : SourceP := .link 35 [12,22,11] true
public def case16n22q61 : SourceP := .rule (.outside (.old 7872256) (.old 4659392) .latest)
public def case16n22q66 : SourceP := .link 36 [21,12,10] false
public def case16n22q67 : SourceP := .link 36 [21,12,10] true
public def case16n22q70 : SourceP := .rule (.outside (.old 7872256) (.old 2528304) .latest)
public def case16n22q75 : SourceP := .link 37 [12,20] false
public def case16n22q76 : SourceP := .link 37 [12,20] true
public def case16n22q92 : SourceP := .link 39 [22,11,10,20] false
public def case16n22q93 : SourceP := .link 39 [22,11,10,20] true
public def case16n22q96 : SourceP := .rule (.outside (.old 7872256) (.old 5541025) .latest)
public def case16n22q103 : SourceP := .rule (.triangle (.old 2528304) .latest (.old 4659392))
public def case16n22q104 : SourceP := .rule (.triangle (.old 4659392) .latest (.old 2528304))
public def case16n22q105 : SourceP := .link 40 [16,12,7] false
public def case16n22q109 : SourceP := .rule (.outside (.old 4659392) (.old 1167532) .latest)
public def case16n22q115 : SourceP := .link 41 [11,7] true
public def case16n22q116 : SourceP := .rule (.three (.old 4659392) (.old 1445546) .latest)
public def case16n22q117 : SourceP := .rule (.triangle (.old 4659392) (.old 1445546) .latest)
public def case16n22q121 : SourceP := .link 42 [22,11,7] true
public def case16n22q123 : SourceP := .rule (.triangle (.old 4659392) (.old 5541025) .latest)
public def case16n22q126 : SourceP := .link 43 [12,15,5] false
public def case16n22q127 : SourceP := .link 43 [12,15,5] true
public def case16n22q136 : SourceP := .link 44 [10,5] true
public def case16n22q137 : SourceP := .rule (.three (.old 2528304) (.old 1445546) .latest)
public def case16n22q142 : SourceP := .link 45 [15,10,5] true
public def case16n22q144 : SourceP := .rule (.triangle (.old 2528304) (.old 5541025) .latest)
public def case16n22q166 : SourceP := .link 48 [11,10,20,7,5] true
public def case16n22q171 : SourceP := .rule (.triangle (.old 1445546) .latest (.old 5541025))
public def case16n22q173 : SourceP := .rule (.four (.old 8380416) (.old 7872256) (.old 4659392) .latest)
public def case16n22q177 : SourceP := .link 49 [22,20] false
public def case16n22q180 : SourceP := .rule (.four (.old 8380416) (.old 4659392) (.old 2528304) .latest)
public def case16n22q182 : SourceP := .rule (.four (.old 8380416) (.old 4659392) (.old 1445546) .latest)
public def case16n22q184 : SourceP := .rule (.four (.old 8380416) (.old 2528304) (.old 1167532) .latest)
public def case16n22q185 : SourceP := .rule (.four (.old 8380416) (.old 2528304) (.old 1445546) .latest)
public def case16n22q196 : SourceP := .link 51 [22,11] true
public def case16n22q199 : SourceP := .rule (.four (.old 7872256) (.old 2528304) (.old 1445546) .latest)
public def case16n22q203 : SourceP := .link 52 [11,10,20] false
public def case16n22q207 : SourceP := .rule (.four (.old 4659392) (.old 2528304) (.old 1445546) .latest)
public def case16n22q208 : SourceP := .rule (.four (.old 4659392) (.old 2528304) (.old 5541025) .latest)
public def case16n22q222 : SourceP := .rule (.transfer (.old 8380416) (.old 7872256) (.old 4659392) (.old 2528304) .latest .high)
public def case16n22q275 : SourceP := .rule (.incidenceEq (.old 8380416) (.old 7872256) (.old 5541025) .latest (.old 4659392) 5)
public def case16n22q285 : SourceP := .rule (.fixed (.old 8380416) (.old 4659392) (.old 7872256) .latest (.excludeSize ⟨9,2⟩))
public def case16n22q357 : SourceP := .rule (.fixed (.old 8380416) (.old 2528304) (.old 1167532) .latest (.excludeSize ⟨9,2⟩))
public def case16n22q371 : SourceP := .rule (.incidenceEq (.old 8380416) (.old 2528304) (.old 4659392) (.old 1445546) .latest 2)
public def case16n22q414 : SourceP := .rule (.transfer (.old 8380416) (.old 1167532) (.old 4659392) (.old 2528304) .latest .high)
public def case16n22q655 : SourceP := .rule (.transfer (.old 7872256) (.old 4659392) (.old 8380416) (.old 1445546) .latest .high)
public def case16n22q695 : SourceP := .rule (.incidenceEq (.old 7872256) (.old 4659392) (.old 1167532) .latest (.old 8380416) 5)
public def case16n22q727 : SourceP := .rule (.transfer (.old 7872256) (.old 2528304) (.old 8380416) (.old 5541025) .latest .high)
public def case16n22q784 : SourceP := .rule (.incidenceEq (.old 7872256) (.old 2528304) (.old 1167532) .latest (.old 8380416) 5)
public def case16n22q822 : SourceP := .rule (.transfer (.old 7872256) (.old 1445546) (.old 4659392) (.old 2528304) .latest .high)
public def case16n22q1154 : SourceP := .rule (.transfer (.old 4659392) (.old 1167532) (.old 8380416) (.old 5541025) .latest .high)
public def case16n22q1192 : SourceP := .rule (.incidenceEq (.old 4659392) (.old 1167532) (.old 7872256) .latest (.old 8380416) 5)
public def case16n22q1525 : SourceP := .rule (.transfer (.old 2528304) (.old 1167532) (.old 8380416) (.old 1445546) .latest .high)
public def case16n22q1552 : SourceP := .rule (.incidenceEq (.old 2528304) (.old 1167532) (.old 7872256) .latest (.old 8380416) 5)
public def case16n22q1592 : SourceP := .rule (.fixed (.old 2528304) (.old 1445546) (.old 7872256) .latest (.excludeSize ⟨9,2⟩))
public def case16n22q2334 : SourceP := .rule (.incidenceEq (.old 1445546) .latest (.old 7872256) (.old 5541025) (.old 4659392) 2)

public def case16n22load : List Ray := [⟨14,3⟩,⟨13,3⟩,⟨13,3⟩,⟨1,0⟩,⟨14,3⟩,⟨1,0⟩,⟨14,3⟩,⟨1,0⟩,⟨13,3⟩,⟨1,0⟩,⟨1,0⟩,⟨1,0⟩,⟨4,1⟩,⟨13,3⟩,⟨1,0⟩,⟨1,0⟩,⟨1,0⟩,⟨1,0⟩,⟨3,1⟩,⟨1,0⟩,⟨3,1⟩,⟨1,0⟩,⟨1,0⟩]
public def case16n22labels : List ℕ := [5541025,1445546,1167532,2528304,4659392,7872256,8380416]
public def case16n22data : StepP :=
  ⟨[⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨3,1⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩],⟨0x1000a000000000000080200000000000100c000000000000400800000000000010800000000000005000000000000000100ca000000000001080a000000000001000a80000000000008420000000000000042000000000000090200000000000400880000000000000088000000000000110800000000000500c000000000000100e000000000000101000000000000020140000000000004018000000000000508000000000000011c0000000000000208000000000000041000000000000007800000000000000508ca10000000000100eaa000000000011d0ac000000000020943000000000004118c00000000000781f00000000000079e00000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001,55,329,0x300000000000000000000000000000000000000000200000000000000d0000000024000000003300000000000000001f000000180000000000002d31000e000012000000080000000000322100000000000000001b0000000000001e00000035000000000000002e000000000000003616000000001a0000000029250000000f00000000001300001c0000000009000000000000000000000000000000000000340000000000000000000000000000000c00000000000000000000000000002200001100070000000000000000000000000000000000000000001523000000000000000000000000000000000000002a0000002f000000001d000b000000002c00170010060000000000000000000014000000002b270000000000000000000a00000019050000000000000000000000000026000400000028000000030000000200010000⟩,⟨⟨0x60606060606060000000000000000000000000000000000000000000000,0x10101010101010000000000000000000000000000000000000000000000⟩,⟨0x50205020404070606030205030205060606050505060202060a0a0a0a0a0a0a0101030100000101010d030101010d010e010e010d0d0e,0x1000100010101010100000100000101010201010101000001020202020202020000010000000000000301000000030003000300030303⟩⟩,
  .showLower 31 ⟨1,0⟩ case16n22q26 (
  .showUpper 23 ⟨7,1⟩ case16n22q27 (
  .showLower 32 ⟨1,0⟩ case16n22q32 (
  .showLower 20 ⟨2,1⟩ case16n22q47 (
  .showUpper 28 ⟨7,1⟩ case16n22q48 (
  .showUpper 29 ⟨8,1⟩ case16n22q55 (
  .showLower 12 ⟨3,1⟩ case16n22q103 (
  .showUpper 25 ⟨6,1⟩ case16n22q103 (
  .showUpper 26 ⟨6,1⟩ case16n22q104 (
  .showLower 41 ⟨1,0⟩ case16n22q116 (
  .showLower 44 ⟨1,0⟩ case16n22q137 (
  .showUpper 30 ⟨5,1⟩ case16n22q222 (
  .showUpper 33 ⟨5,1⟩ case16n22q414 (
  .showUpper 38 ⟨5,1⟩ case16n22q822 (
  .showLower 37 ⟨5,2⟩ case16n22q75 (
  .split 20 ⟨2,1⟩ (
  .showUpper 34 ⟨4,1⟩ case16n22q50 (
  .showUpper 37 ⟨5,2⟩ case16n22q76 (
  .showUpper 29 ⟨7,1⟩ case16n22q55 (
  .split 10 ⟨0,0⟩ (
  .showLower 5 ⟨1,0⟩ case16n22q136 (
  .showUpper 44 ⟨1,0⟩ case16n22q136 (
  .showLower 32 ⟨2,0⟩ case16n22q185 (
  .showLower 15 ⟨1,0⟩ case16n22q31 (
  .showLower 43 ⟨5,1⟩ case16n22q126 (
  .showUpper 27 ⟨9,2⟩ case16n22q784 (
  .clash case16n22q1525))))))) (
  .split 7 ⟨0,0⟩ (
  .showLower 11 ⟨1,0⟩ case16n22q115 (
  .showUpper 41 ⟨1,0⟩ case16n22q115 (
  .showLower 31 ⟨2,0⟩ case16n22q182 (
  .showLower 22 ⟨1,0⟩ case16n22q25 (
  .showLower 35 ⟨5,1⟩ case16n22q57 (
  .showUpper 24 ⟨9,2⟩ case16n22q1192 (
  .clash case16n22q655))))))) (
  .split 22 ⟨0,0⟩ (
  .showLower 16 ⟨1,0⟩ case16n22q25 (
  .showUpper 34 ⟨3,1⟩ case16n22q50 (
  .showLower 40 ⟨5,1⟩ case16n22q105 (
  .showUpper 27 ⟨9,2⟩ case16n22q695 (
  .clash case16n22q1154))))) (
  .split 15 ⟨0,0⟩ (
  .showLower 21 ⟨1,0⟩ case16n22q31 (
  .showUpper 34 ⟨3,1⟩ case16n22q50 (
  .showLower 36 ⟨5,1⟩ case16n22q66 (
  .showUpper 24 ⟨9,2⟩ case16n22q1552 (
  .clash case16n22q727))))) (
  .split 11 ⟨0,0⟩ (
  .showUpper 41 ⟨1,0⟩ case16n22q115 (
  .showUpper 48 ⟨5,1⟩ case16n22q166 (
  .showLower 44 ⟨2,0⟩ case16n22q207 (
  .showUpper 29 ⟨6,1⟩ case16n22q171 (
  .showLower 5 ⟨1,0⟩ case16n22q136 (
  .clash case16n22q13)))))) (
  .showUpper 5 ⟨0,0⟩ case16n22q13 (
  .showLower 29 ⟨7,1⟩ case16n22q13 (
  .showUpper 48 ⟨5,1⟩ case16n22q166 (
  .clash case16n22q171)))))))))))) (
  .split 10 ⟨0,0⟩ (
  .showUpper 36 ⟨4,1⟩ case16n22q67 (
  .showLower 5 ⟨1,0⟩ case16n22q136 (
  .showUpper 44 ⟨1,0⟩ case16n22q136 (
  .showUpper 45 ⟨2,0⟩ case16n22q142 (
  .showUpper 24 ⟨9,2⟩ case16n22q199 (
  .showUpper 24 ⟨8,2⟩ case16n22q1592 (
  .showLower 41 ⟨2,0⟩ case16n22q207 (
  .showUpper 35 ⟨4,1⟩ case16n22q61 (
  .showLower 11 ⟨1,0⟩ case16n22q115 (
  .showLower 7 ⟨1,0⟩ case16n22q115 (
  .showLower 32 ⟨2,0⟩ case16n22q371 (
  .showUpper 22 ⟨0,0⟩ case16n22q57 (
  .showLower 15 ⟨1,0⟩ case16n22q31 (
  .showLower 29 ⟨7,1⟩ case16n22q13 (
  .showUpper 42 ⟨2,0⟩ case16n22q121 (
  .clash case16n22q208)))))))))))))))) (
  .split 7 ⟨0,0⟩ (
  .showLower 11 ⟨1,0⟩ case16n22q115 (
  .showUpper 41 ⟨1,0⟩ case16n22q115 (
  .showUpper 42 ⟨2,0⟩ case16n22q121 (
  .showLower 52 ⟨5,1⟩ case16n22q203 (
  .showUpper 28 ⟨6,1⟩ case16n22q117 (
  .showLower 44 ⟨2,0⟩ case16n22q207 (
  .showLower 39 ⟨6,1⟩ case16n22q2334 (
  .showUpper 29 ⟨7,1⟩ case16n22q123 (
  .showLower 29 ⟨7,1⟩ case16n22q96 (
  .showLower 5 ⟨1,0⟩ case16n22q136 (
  .showLower 22 ⟨1,0⟩ case16n22q93 (
  .showUpper 15 ⟨0,0⟩ case16n22q13 (
  .showUpper 45 ⟨2,0⟩ case16n22q142 (
  .clash case16n22q208)))))))))))))) (
  .split 22 ⟨0,0⟩ (
  .showUpper 31 ⟨1,0⟩ case16n22q25 (
  .showUpper 35 ⟨4,1⟩ case16n22q58 (
  .showUpper 24 ⟨9,2⟩ case16n22q173 (
  .showUpper 24 ⟨8,2⟩ case16n22q285 (
  .showLower 32 ⟨2,0⟩ case16n22q180 (
  .showUpper 36 ⟨4,1⟩ case16n22q70 (
  .showLower 21 ⟨1,0⟩ case16n22q31 (
  .clash case16n22q66)))))))) (
  .showLower 39 ⟨5,1⟩ case16n22q92 (
  .showLower 49 ⟨4,1⟩ case16n22q177 (
  .split 15 ⟨0,0⟩ (
  .showUpper 32 ⟨1,0⟩ case16n22q31 (
  .showUpper 43 ⟨4,1⟩ case16n22q127 (
  .showUpper 27 ⟨9,2⟩ case16n22q184 (
  .showUpper 27 ⟨8,2⟩ case16n22q357 (
  .showLower 31 ⟨2,0⟩ case16n22q180 (
  .showUpper 40 ⟨4,1⟩ case16n22q109 (
  .showLower 16 ⟨1,0⟩ case16n22q25 (
  .clash case16n22q105)))))))) (
  .showLower 34 ⟨5,1⟩ case16n22q49 (
  .split 11 ⟨0,0⟩ (
  .showUpper 39 ⟨5,1⟩ case16n22q93 (
  .showUpper 41 ⟨1,0⟩ case16n22q115 (
  .showUpper 51 ⟨1,0⟩ case16n22q196 (
  .showUpper 29 ⟨7,1⟩ case16n22q275 (
  .showLower 44 ⟨2,0⟩ case16n22q207 (
  .showUpper 5 ⟨0,0⟩ case16n22q13 (
  .clash case16n22q136))))))) (
  .showUpper 5 ⟨0,0⟩ case16n22q13 (
  .showLower 29 ⟨8,1⟩ case16n22q13 (
  .showUpper 45 ⟨2,0⟩ case16n22q142 (
  .clash case16n22q144))))))))))))))))))))))))))),
  []⟩

public theorem case16n22ok :
    case16n22data.check series5 case16n22load case16n22labels=true := by decide +kernel

public theorem case16n22no (o : series5.Valid ι F) (h : Geometry (series5.t.val ι) F) :
    ¬NodeP F (values ι case16n22load) case16n22labels :=
  StepP.reject o h case16n22ok trivial

public def case16n21q13 : SourceP := .link 29 [0,21,16,11,10,20,7,5] false
public def case16n21q25 : SourceP := .link 31 [22,16] true
public def case16n21q26 : SourceP := .rule (.three (.old 8380416) (.old 4659392) .latest)
public def case16n21q27 : SourceP := .rule (.triangle (.old 8380416) (.old 4659392) .latest)
public def case16n21q31 : SourceP := .link 32 [15,21] true
public def case16n21q32 : SourceP := .rule (.three (.old 8380416) (.old 2528304) .latest)
public def case16n21q47 : SourceP := .rule (.triangle (.old 1445546) .latest (.old 8380416))
public def case16n21q48 : SourceP := .rule (.triangle (.old 8380416) .latest (.old 1445546))
public def case16n21q49 : SourceP := .link 34 [21,16,20] false
public def case16n21q50 : SourceP := .link 34 [21,16,20] true
public def case16n21q55 : SourceP := .rule (.triangle (.old 8380416) .latest (.old 3476641))
public def case16n21q57 : SourceP := .link 35 [22,12,11] false
public def case16n21q58 : SourceP := .link 35 [22,12,11] true
public def case16n21q61 : SourceP := .rule (.outside (.old 7872256) (.old 4659392) .latest)
public def case16n21q66 : SourceP := .link 36 [12,21,10] false
public def case16n21q67 : SourceP := .link 36 [12,21,10] true
public def case16n21q70 : SourceP := .rule (.outside (.old 7872256) (.old 2528304) .latest)
public def case16n21q75 : SourceP := .link 37 [12,20] false
public def case16n21q76 : SourceP := .link 37 [12,20] true
public def case16n21q92 : SourceP := .link 39 [21,11,10,20] false
public def case16n21q93 : SourceP := .link 39 [21,11,10,20] true
public def case16n21q96 : SourceP := .rule (.outside (.old 7872256) (.old 3476641) .latest)
public def case16n21q103 : SourceP := .rule (.triangle (.old 2528304) .latest (.old 4659392))
public def case16n21q104 : SourceP := .rule (.triangle (.old 4659392) .latest (.old 2528304))
public def case16n21q105 : SourceP := .link 40 [12,16,7] false
public def case16n21q106 : SourceP := .link 40 [12,16,7] true
public def case16n21q115 : SourceP := .link 41 [11,7] true
public def case16n21q116 : SourceP := .rule (.three (.old 4659392) (.old 1445546) .latest)
public def case16n21q121 : SourceP := .link 42 [16,11,7] true
public def case16n21q123 : SourceP := .rule (.triangle (.old 4659392) (.old 3476641) .latest)
public def case16n21q126 : SourceP := .link 43 [15,12,5] false
public def case16n21q130 : SourceP := .rule (.outside (.old 2528304) (.old 1167532) .latest)
public def case16n21q136 : SourceP := .link 44 [10,5] true
public def case16n21q137 : SourceP := .rule (.three (.old 2528304) (.old 1445546) .latest)
public def case16n21q138 : SourceP := .rule (.triangle (.old 2528304) (.old 1445546) .latest)
public def case16n21q142 : SourceP := .link 45 [21,10,5] true
public def case16n21q144 : SourceP := .rule (.triangle (.old 2528304) (.old 3476641) .latest)
public def case16n21q166 : SourceP := .link 48 [11,10,20,7,5] true
public def case16n21q171 : SourceP := .rule (.triangle (.old 1445546) .latest (.old 3476641))
public def case16n21q174 : SourceP := .rule (.four (.old 8380416) (.old 7872256) (.old 2528304) .latest)
public def case16n21q177 : SourceP := .link 49 [21,20] false
public def case16n21q180 : SourceP := .rule (.four (.old 8380416) (.old 4659392) (.old 2528304) .latest)
public def case16n21q181 : SourceP := .rule (.four (.old 8380416) (.old 4659392) (.old 1167532) .latest)
public def case16n21q182 : SourceP := .rule (.four (.old 8380416) (.old 4659392) (.old 1445546) .latest)
public def case16n21q185 : SourceP := .rule (.four (.old 8380416) (.old 2528304) (.old 1445546) .latest)
public def case16n21q194 : SourceP := .rule (.four (.old 7872256) (.old 4659392) (.old 1445546) .latest)
public def case16n21q199 : SourceP := .link 51 [21,10] true
public def case16n21q203 : SourceP := .link 52 [11,10,20] false
public def case16n21q207 : SourceP := .rule (.four (.old 4659392) (.old 2528304) (.old 1445546) .latest)
public def case16n21q208 : SourceP := .rule (.four (.old 4659392) (.old 2528304) (.old 3476641) .latest)
public def case16n21q222 : SourceP := .rule (.transfer (.old 8380416) (.old 7872256) (.old 4659392) (.old 2528304) .latest .high)
public def case16n21q280 : SourceP := .rule (.incidenceEq (.old 8380416) (.old 7872256) (.old 3476641) .latest (.old 2528304) 5)
public def case16n21q292 : SourceP := .rule (.fixed (.old 8380416) (.old 4659392) (.old 1167532) .latest (.excludeSize ⟨9,2⟩))
public def case16n21q306 : SourceP := .rule (.incidenceEq (.old 8380416) (.old 4659392) (.old 2528304) (.old 1445546) .latest 2)
public def case16n21q350 : SourceP := .rule (.fixed (.old 8380416) (.old 2528304) (.old 7872256) .latest (.excludeSize ⟨9,2⟩))
public def case16n21q414 : SourceP := .rule (.transfer (.old 8380416) (.old 1167532) (.old 4659392) (.old 2528304) .latest .high)
public def case16n21q658 : SourceP := .rule (.transfer (.old 7872256) (.old 4659392) (.old 8380416) (.old 3476641) .latest .high)
public def case16n21q715 : SourceP := .rule (.incidenceEq (.old 7872256) (.old 4659392) (.old 1167532) .latest (.old 8380416) 5)
public def case16n21q754 : SourceP := .rule (.transfer (.old 7872256) (.old 2528304) (.old 8380416) (.old 1445546) .latest .high)
public def case16n21q794 : SourceP := .rule (.incidenceEq (.old 7872256) (.old 2528304) (.old 1167532) .latest (.old 8380416) 5)
public def case16n21q822 : SourceP := .rule (.transfer (.old 7872256) (.old 1445546) (.old 4659392) (.old 2528304) .latest .high)
public def case16n21q1151 : SourceP := .rule (.transfer (.old 4659392) (.old 1167532) (.old 8380416) (.old 1445546) .latest .high)
public def case16n21q1178 : SourceP := .rule (.incidenceEq (.old 4659392) (.old 1167532) (.old 7872256) .latest (.old 8380416) 5)
public def case16n21q1218 : SourceP := .rule (.fixed (.old 4659392) (.old 1445546) (.old 7872256) .latest (.excludeSize ⟨9,2⟩))
public def case16n21q1499 : SourceP := .rule (.transfer (.old 2528304) (.old 1167532) (.old 8380416) (.old 3476641) .latest .high)
public def case16n21q1537 : SourceP := .rule (.incidenceEq (.old 2528304) (.old 1167532) (.old 7872256) .latest (.old 8380416) 5)
public def case16n21q2336 : SourceP := .rule (.incidenceEq (.old 1445546) .latest (.old 7872256) (.old 3476641) (.old 2528304) 2)

public def case16n21load : List Ray := [⟨14,3⟩,⟨13,3⟩,⟨13,3⟩,⟨1,0⟩,⟨14,3⟩,⟨1,0⟩,⟨14,3⟩,⟨1,0⟩,⟨13,3⟩,⟨1,0⟩,⟨1,0⟩,⟨1,0⟩,⟨4,1⟩,⟨13,3⟩,⟨1,0⟩,⟨1,0⟩,⟨1,0⟩,⟨1,0⟩,⟨3,1⟩,⟨1,0⟩,⟨3,1⟩,⟨1,0⟩,⟨1,0⟩]
public def case16n21labels : List ℕ := [3476641,1445546,1167532,2528304,4659392,7872256,8380416]
public def case16n21data : StepP :=
  ⟨[⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨3,1⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩],⟨0x1000a000000000000100800000000000100c000000000000200400000000000011000000000000003000000000000000100ca000000000001100a000000000001000a80000000000200420000000000000042000000000000090200000000000010880000000000000088000000000000110800000000000300c000000000000100e000000000000101000000000000020140000000000004018000000000000310000000000000011c0000000000000208000000000000041000000000000007800000000000000310ca10000000000100eaa000000000011d0ac000000000020943000000000004118c00000000000781f00000000000079e00000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001,55,281,0x22000000002a00000000001c0000002d0000001b0008001e001200000000000000000000000000000000000000000933003200000000130020000000000000312c000000290000002100000000000000000027000000350000000000000000000a00000000000000000f0000000000001400000c1f000000000000000000000000000034000000000000001d0000000000000000000700110000000000000000000000000000240000002f00000000000000001600260000000000000000000e2b0000000b000000000000000028000000000000000610000023000000170000002e001a1500002500360d00180000000000001900050000000000003000000000000000000400000000000000030000000200010000⟩,⟨⟨0x60606060606060000000000000000000000000000000000000000000000,0x10101010101010000000000000000000000000000000000000000000000⟩,⟨0x50205020404070606030205030205060606050505060202060a0a0a0a0a0a0a0101030100000101010d030101010d010e010e010d0d0e,0x1000100010101010100000100000101010201010101000001020202020202020000010000000000000301000000030003000300030303⟩⟩,
  .showLower 31 ⟨1,0⟩ case16n21q26 (
  .showUpper 23 ⟨7,1⟩ case16n21q27 (
  .showLower 32 ⟨1,0⟩ case16n21q32 (
  .showLower 20 ⟨2,1⟩ case16n21q47 (
  .showUpper 28 ⟨7,1⟩ case16n21q48 (
  .showUpper 29 ⟨8,1⟩ case16n21q55 (
  .showLower 12 ⟨3,1⟩ case16n21q103 (
  .showUpper 25 ⟨6,1⟩ case16n21q103 (
  .showUpper 26 ⟨6,1⟩ case16n21q104 (
  .showLower 41 ⟨1,0⟩ case16n21q116 (
  .showLower 44 ⟨1,0⟩ case16n21q137 (
  .showUpper 30 ⟨5,1⟩ case16n21q222 (
  .showUpper 33 ⟨5,1⟩ case16n21q414 (
  .showUpper 38 ⟨5,1⟩ case16n21q822 (
  .showLower 37 ⟨5,2⟩ case16n21q75 (
  .split 20 ⟨2,1⟩ (
  .showUpper 34 ⟨4,1⟩ case16n21q50 (
  .showUpper 37 ⟨5,2⟩ case16n21q76 (
  .showUpper 29 ⟨7,1⟩ case16n21q55 (
  .split 11 ⟨0,0⟩ (
  .showLower 7 ⟨1,0⟩ case16n21q115 (
  .showUpper 41 ⟨1,0⟩ case16n21q115 (
  .showLower 31 ⟨2,0⟩ case16n21q182 (
  .showLower 16 ⟨1,0⟩ case16n21q25 (
  .showLower 40 ⟨5,1⟩ case16n21q105 (
  .showUpper 27 ⟨9,2⟩ case16n21q715 (
  .clash case16n21q1151))))))) (
  .split 5 ⟨0,0⟩ (
  .showLower 10 ⟨1,0⟩ case16n21q136 (
  .showUpper 44 ⟨1,0⟩ case16n21q136 (
  .showLower 32 ⟨2,0⟩ case16n21q185 (
  .showLower 21 ⟨1,0⟩ case16n21q31 (
  .showLower 36 ⟨5,1⟩ case16n21q66 (
  .showUpper 24 ⟨9,2⟩ case16n21q1537 (
  .clash case16n21q754))))))) (
  .split 21 ⟨0,0⟩ (
  .showLower 15 ⟨1,0⟩ case16n21q31 (
  .showUpper 34 ⟨3,1⟩ case16n21q50 (
  .showLower 43 ⟨5,1⟩ case16n21q126 (
  .showUpper 27 ⟨9,2⟩ case16n21q794 (
  .clash case16n21q1499))))) (
  .split 16 ⟨0,0⟩ (
  .showLower 22 ⟨1,0⟩ case16n21q25 (
  .showUpper 34 ⟨3,1⟩ case16n21q50 (
  .showLower 35 ⟨5,1⟩ case16n21q57 (
  .showUpper 24 ⟨9,2⟩ case16n21q1178 (
  .clash case16n21q658))))) (
  .split 10 ⟨0,0⟩ (
  .showUpper 44 ⟨1,0⟩ case16n21q136 (
  .showUpper 48 ⟨5,1⟩ case16n21q166 (
  .showLower 41 ⟨2,0⟩ case16n21q207 (
  .showUpper 29 ⟨6,1⟩ case16n21q171 (
  .showLower 7 ⟨1,0⟩ case16n21q115 (
  .clash case16n21q13)))))) (
  .showUpper 7 ⟨0,0⟩ case16n21q13 (
  .showLower 29 ⟨7,1⟩ case16n21q13 (
  .showUpper 48 ⟨5,1⟩ case16n21q166 (
  .clash case16n21q171)))))))))))) (
  .split 11 ⟨0,0⟩ (
  .showUpper 35 ⟨4,1⟩ case16n21q58 (
  .showLower 7 ⟨1,0⟩ case16n21q115 (
  .showUpper 41 ⟨1,0⟩ case16n21q115 (
  .showUpper 42 ⟨2,0⟩ case16n21q121 (
  .showUpper 24 ⟨9,2⟩ case16n21q194 (
  .showUpper 24 ⟨8,2⟩ case16n21q1218 (
  .showLower 44 ⟨2,0⟩ case16n21q207 (
  .showUpper 36 ⟨4,1⟩ case16n21q70 (
  .showLower 10 ⟨1,0⟩ case16n21q136 (
  .showLower 5 ⟨1,0⟩ case16n21q136 (
  .showLower 31 ⟨2,0⟩ case16n21q306 (
  .showUpper 21 ⟨0,0⟩ case16n21q66 (
  .showLower 16 ⟨1,0⟩ case16n21q25 (
  .showLower 29 ⟨7,1⟩ case16n21q13 (
  .showUpper 45 ⟨2,0⟩ case16n21q142 (
  .clash case16n21q208)))))))))))))))) (
  .split 5 ⟨0,0⟩ (
  .showLower 10 ⟨1,0⟩ case16n21q136 (
  .showUpper 44 ⟨1,0⟩ case16n21q136 (
  .showUpper 45 ⟨2,0⟩ case16n21q142 (
  .showLower 52 ⟨5,1⟩ case16n21q203 (
  .showUpper 28 ⟨6,1⟩ case16n21q138 (
  .showLower 41 ⟨2,0⟩ case16n21q207 (
  .showLower 39 ⟨6,1⟩ case16n21q2336 (
  .showUpper 29 ⟨7,1⟩ case16n21q144 (
  .showLower 29 ⟨7,1⟩ case16n21q96 (
  .showLower 7 ⟨1,0⟩ case16n21q115 (
  .showLower 21 ⟨1,0⟩ case16n21q93 (
  .showUpper 16 ⟨0,0⟩ case16n21q13 (
  .showUpper 42 ⟨2,0⟩ case16n21q121 (
  .clash case16n21q208)))))))))))))) (
  .split 21 ⟨0,0⟩ (
  .showUpper 32 ⟨1,0⟩ case16n21q31 (
  .showUpper 36 ⟨4,1⟩ case16n21q67 (
  .showUpper 24 ⟨9,2⟩ case16n21q174 (
  .showUpper 24 ⟨8,2⟩ case16n21q350 (
  .showLower 31 ⟨2,0⟩ case16n21q180 (
  .showUpper 35 ⟨4,1⟩ case16n21q61 (
  .showLower 22 ⟨1,0⟩ case16n21q25 (
  .clash case16n21q57)))))))) (
  .showLower 39 ⟨5,1⟩ case16n21q92 (
  .showLower 49 ⟨4,1⟩ case16n21q177 (
  .split 16 ⟨0,0⟩ (
  .showUpper 31 ⟨1,0⟩ case16n21q25 (
  .showUpper 40 ⟨4,1⟩ case16n21q106 (
  .showUpper 27 ⟨9,2⟩ case16n21q181 (
  .showUpper 27 ⟨8,2⟩ case16n21q292 (
  .showLower 32 ⟨2,0⟩ case16n21q180 (
  .showUpper 43 ⟨4,1⟩ case16n21q130 (
  .showLower 15 ⟨1,0⟩ case16n21q31 (
  .clash case16n21q126)))))))) (
  .showLower 34 ⟨5,1⟩ case16n21q49 (
  .split 10 ⟨0,0⟩ (
  .showUpper 39 ⟨5,1⟩ case16n21q93 (
  .showUpper 44 ⟨1,0⟩ case16n21q136 (
  .showUpper 51 ⟨1,0⟩ case16n21q199 (
  .showUpper 29 ⟨7,1⟩ case16n21q280 (
  .showLower 41 ⟨2,0⟩ case16n21q207 (
  .showUpper 7 ⟨0,0⟩ case16n21q13 (
  .clash case16n21q115))))))) (
  .showUpper 7 ⟨0,0⟩ case16n21q13 (
  .showLower 29 ⟨8,1⟩ case16n21q13 (
  .showUpper 42 ⟨2,0⟩ case16n21q121 (
  .clash case16n21q123))))))))))))))))))))))))))),
  []⟩

public theorem case16n21ok :
    case16n21data.check series5 case16n21load case16n21labels=true := by decide +kernel

public theorem case16n21no (o : series5.Valid ι F) (h : Geometry (series5.t.val ι) F) :
    ¬NodeP F (values ι case16n21load) case16n21labels :=
  StepP.reject o h case16n21ok trivial

#print axioms case16n25ok
#print axioms case16n25no
#print axioms case16n24ok
#print axioms case16n24no
#print axioms case16n23ok
#print axioms case16n23no
#print axioms case16n22ok
#print axioms case16n22no
#print axioms case16n21ok
#print axioms case16n21no

end Nano.Pivots
