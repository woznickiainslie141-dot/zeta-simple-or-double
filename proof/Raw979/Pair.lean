/-
Kristian Muri Knausgård, 25 December 2026.
STVA217, RH Wave-2 K=30, simple-or-double.
Source https://github.com/josusanmartin/riemann/blob/b1a98d615a8cc9d7a3e9da20b4d31ad3701d141b/submissions/knausgard-rh-wave2-stva217-k30-s33-simple-or-double/proof/Solution.lean
SPDX-License-Identifier: Apache-2.0
Modified local extraction. Extracted AA from chunk 27. Repartitioned tab_check and the five hat proofs by rows. Added pair_all and raw_pair_eq using the published four-case proof.
-/
import Raw979.AAEquiv

section Src_Distinct67_WPF_MomAASCheck
set_option maxHeartbeats 8000000
set_option maxRecDepth 200000
namespace Distinct67.WPF.MAA
open Distinct67.WPF.Raw
private theorem aaTail45 : tabOK factT lets flats oDen ((rawW.take 191).drop 45) ((oTab.take 191).drop 45) = true := by decide +kernel
private theorem aaRow44 : rowOK factT lets flats oDen (rawW.getD 44 []) ((rawW.take 191).drop 44) (oTab.getD 44 []) = true := by decide +kernel
private theorem aaTail44 : tabOK factT lets flats oDen ((rawW.take 191).drop 44) ((oTab.take 191).drop 44) = true :=
  aaTabStep (rawW.getD 44 []) ((rawW.take 191).drop 45) (oTab.getD 44 []) ((oTab.take 191).drop 45) aaRow44 aaTail45
private theorem aaRow43 : rowOK factT lets flats oDen (rawW.getD 43 []) ((rawW.take 191).drop 43) (oTab.getD 43 []) = true := by decide +kernel
private theorem aaTail43 : tabOK factT lets flats oDen ((rawW.take 191).drop 43) ((oTab.take 191).drop 43) = true :=
  aaTabStep (rawW.getD 43 []) ((rawW.take 191).drop 44) (oTab.getD 43 []) ((oTab.take 191).drop 44) aaRow43 aaTail44
private theorem aaRow42 : rowOK factT lets flats oDen (rawW.getD 42 []) ((rawW.take 191).drop 42) (oTab.getD 42 []) = true := by decide +kernel
private theorem aaTail42 : tabOK factT lets flats oDen ((rawW.take 191).drop 42) ((oTab.take 191).drop 42) = true :=
  aaTabStep (rawW.getD 42 []) ((rawW.take 191).drop 43) (oTab.getD 42 []) ((oTab.take 191).drop 43) aaRow42 aaTail43
private theorem aaRow41 : rowOK factT lets flats oDen (rawW.getD 41 []) ((rawW.take 191).drop 41) (oTab.getD 41 []) = true := by decide +kernel
private theorem aaTail41 : tabOK factT lets flats oDen ((rawW.take 191).drop 41) ((oTab.take 191).drop 41) = true :=
  aaTabStep (rawW.getD 41 []) ((rawW.take 191).drop 42) (oTab.getD 41 []) ((oTab.take 191).drop 42) aaRow41 aaTail42
private theorem aaRow40 : rowOK factT lets flats oDen (rawW.getD 40 []) ((rawW.take 191).drop 40) (oTab.getD 40 []) = true := by decide +kernel
private theorem aaTail40 : tabOK factT lets flats oDen ((rawW.take 191).drop 40) ((oTab.take 191).drop 40) = true :=
  aaTabStep (rawW.getD 40 []) ((rawW.take 191).drop 41) (oTab.getD 40 []) ((oTab.take 191).drop 41) aaRow40 aaTail41
private theorem aaRow39 : rowOK factT lets flats oDen (rawW.getD 39 []) ((rawW.take 191).drop 39) (oTab.getD 39 []) = true := by decide +kernel
private theorem aaTail39 : tabOK factT lets flats oDen ((rawW.take 191).drop 39) ((oTab.take 191).drop 39) = true :=
  aaTabStep (rawW.getD 39 []) ((rawW.take 191).drop 40) (oTab.getD 39 []) ((oTab.take 191).drop 40) aaRow39 aaTail40
private theorem aaRow38 : rowOK factT lets flats oDen (rawW.getD 38 []) ((rawW.take 191).drop 38) (oTab.getD 38 []) = true := by decide +kernel
private theorem aaTail38 : tabOK factT lets flats oDen ((rawW.take 191).drop 38) ((oTab.take 191).drop 38) = true :=
  aaTabStep (rawW.getD 38 []) ((rawW.take 191).drop 39) (oTab.getD 38 []) ((oTab.take 191).drop 39) aaRow38 aaTail39
private theorem aaRow37 : rowOK factT lets flats oDen (rawW.getD 37 []) ((rawW.take 191).drop 37) (oTab.getD 37 []) = true := by decide +kernel
private theorem aaTail37 : tabOK factT lets flats oDen ((rawW.take 191).drop 37) ((oTab.take 191).drop 37) = true :=
  aaTabStep (rawW.getD 37 []) ((rawW.take 191).drop 38) (oTab.getD 37 []) ((oTab.take 191).drop 38) aaRow37 aaTail38
private theorem aaRow36 : rowOK factT lets flats oDen (rawW.getD 36 []) ((rawW.take 191).drop 36) (oTab.getD 36 []) = true := by decide +kernel
private theorem aaTail36 : tabOK factT lets flats oDen ((rawW.take 191).drop 36) ((oTab.take 191).drop 36) = true :=
  aaTabStep (rawW.getD 36 []) ((rawW.take 191).drop 37) (oTab.getD 36 []) ((oTab.take 191).drop 37) aaRow36 aaTail37
private theorem aaRow35 : rowOK factT lets flats oDen (rawW.getD 35 []) ((rawW.take 191).drop 35) (oTab.getD 35 []) = true := by decide +kernel
private theorem aaTail35 : tabOK factT lets flats oDen ((rawW.take 191).drop 35) ((oTab.take 191).drop 35) = true :=
  aaTabStep (rawW.getD 35 []) ((rawW.take 191).drop 36) (oTab.getD 35 []) ((oTab.take 191).drop 36) aaRow35 aaTail36
private theorem aaRow34 : rowOK factT lets flats oDen (rawW.getD 34 []) ((rawW.take 191).drop 34) (oTab.getD 34 []) = true := by decide +kernel
private theorem aaTail34 : tabOK factT lets flats oDen ((rawW.take 191).drop 34) ((oTab.take 191).drop 34) = true :=
  aaTabStep (rawW.getD 34 []) ((rawW.take 191).drop 35) (oTab.getD 34 []) ((oTab.take 191).drop 35) aaRow34 aaTail35
private theorem aaRow33 : rowOK factT lets flats oDen (rawW.getD 33 []) ((rawW.take 191).drop 33) (oTab.getD 33 []) = true := by decide +kernel
private theorem aaTail33 : tabOK factT lets flats oDen ((rawW.take 191).drop 33) ((oTab.take 191).drop 33) = true :=
  aaTabStep (rawW.getD 33 []) ((rawW.take 191).drop 34) (oTab.getD 33 []) ((oTab.take 191).drop 34) aaRow33 aaTail34
private theorem aaRow32 : rowOK factT lets flats oDen (rawW.getD 32 []) ((rawW.take 191).drop 32) (oTab.getD 32 []) = true := by decide +kernel
private theorem aaTail32 : tabOK factT lets flats oDen ((rawW.take 191).drop 32) ((oTab.take 191).drop 32) = true :=
  aaTabStep (rawW.getD 32 []) ((rawW.take 191).drop 33) (oTab.getD 32 []) ((oTab.take 191).drop 33) aaRow32 aaTail33
private theorem aaRow31 : rowOK factT lets flats oDen (rawW.getD 31 []) ((rawW.take 191).drop 31) (oTab.getD 31 []) = true := by decide +kernel
private theorem aaTail31 : tabOK factT lets flats oDen ((rawW.take 191).drop 31) ((oTab.take 191).drop 31) = true :=
  aaTabStep (rawW.getD 31 []) ((rawW.take 191).drop 32) (oTab.getD 31 []) ((oTab.take 191).drop 32) aaRow31 aaTail32
private theorem aaRow30 : rowOK factT lets flats oDen (rawW.getD 30 []) ((rawW.take 191).drop 30) (oTab.getD 30 []) = true := by decide +kernel
private theorem aaTail30 : tabOK factT lets flats oDen ((rawW.take 191).drop 30) ((oTab.take 191).drop 30) = true :=
  aaTabStep (rawW.getD 30 []) ((rawW.take 191).drop 31) (oTab.getD 30 []) ((oTab.take 191).drop 31) aaRow30 aaTail31
private theorem aaRow29 : rowOK factT lets flats oDen (rawW.getD 29 []) ((rawW.take 191).drop 29) (oTab.getD 29 []) = true := by decide +kernel
private theorem aaTail29 : tabOK factT lets flats oDen ((rawW.take 191).drop 29) ((oTab.take 191).drop 29) = true :=
  aaTabStep (rawW.getD 29 []) ((rawW.take 191).drop 30) (oTab.getD 29 []) ((oTab.take 191).drop 30) aaRow29 aaTail30
private theorem aaRow28 : rowOK factT lets flats oDen (rawW.getD 28 []) ((rawW.take 191).drop 28) (oTab.getD 28 []) = true := by decide +kernel
private theorem aaTail28 : tabOK factT lets flats oDen ((rawW.take 191).drop 28) ((oTab.take 191).drop 28) = true :=
  aaTabStep (rawW.getD 28 []) ((rawW.take 191).drop 29) (oTab.getD 28 []) ((oTab.take 191).drop 29) aaRow28 aaTail29
private theorem aaRow27 : rowOK factT lets flats oDen (rawW.getD 27 []) ((rawW.take 191).drop 27) (oTab.getD 27 []) = true := by decide +kernel
private theorem aaTail27 : tabOK factT lets flats oDen ((rawW.take 191).drop 27) ((oTab.take 191).drop 27) = true :=
  aaTabStep (rawW.getD 27 []) ((rawW.take 191).drop 28) (oTab.getD 27 []) ((oTab.take 191).drop 28) aaRow27 aaTail28
private theorem aaRow26 : rowOK factT lets flats oDen (rawW.getD 26 []) ((rawW.take 191).drop 26) (oTab.getD 26 []) = true := by decide +kernel
private theorem aaTail26 : tabOK factT lets flats oDen ((rawW.take 191).drop 26) ((oTab.take 191).drop 26) = true :=
  aaTabStep (rawW.getD 26 []) ((rawW.take 191).drop 27) (oTab.getD 26 []) ((oTab.take 191).drop 27) aaRow26 aaTail27
private theorem aaRow25 : rowOK factT lets flats oDen (rawW.getD 25 []) ((rawW.take 191).drop 25) (oTab.getD 25 []) = true := by decide +kernel
private theorem aaTail25 : tabOK factT lets flats oDen ((rawW.take 191).drop 25) ((oTab.take 191).drop 25) = true :=
  aaTabStep (rawW.getD 25 []) ((rawW.take 191).drop 26) (oTab.getD 25 []) ((oTab.take 191).drop 26) aaRow25 aaTail26
private theorem aaRow24 : rowOK factT lets flats oDen (rawW.getD 24 []) ((rawW.take 191).drop 24) (oTab.getD 24 []) = true := by decide +kernel
private theorem aaTail24 : tabOK factT lets flats oDen ((rawW.take 191).drop 24) ((oTab.take 191).drop 24) = true :=
  aaTabStep (rawW.getD 24 []) ((rawW.take 191).drop 25) (oTab.getD 24 []) ((oTab.take 191).drop 25) aaRow24 aaTail25
private theorem aaRow23 : rowOK factT lets flats oDen (rawW.getD 23 []) ((rawW.take 191).drop 23) (oTab.getD 23 []) = true := by decide +kernel
private theorem aaTail23 : tabOK factT lets flats oDen ((rawW.take 191).drop 23) ((oTab.take 191).drop 23) = true :=
  aaTabStep (rawW.getD 23 []) ((rawW.take 191).drop 24) (oTab.getD 23 []) ((oTab.take 191).drop 24) aaRow23 aaTail24
private theorem aaRow22 : rowOK factT lets flats oDen (rawW.getD 22 []) ((rawW.take 191).drop 22) (oTab.getD 22 []) = true := by decide +kernel
private theorem aaTail22 : tabOK factT lets flats oDen ((rawW.take 191).drop 22) ((oTab.take 191).drop 22) = true :=
  aaTabStep (rawW.getD 22 []) ((rawW.take 191).drop 23) (oTab.getD 22 []) ((oTab.take 191).drop 23) aaRow22 aaTail23
private theorem aaRow21 : rowOK factT lets flats oDen (rawW.getD 21 []) ((rawW.take 191).drop 21) (oTab.getD 21 []) = true := by decide +kernel
private theorem aaTail21 : tabOK factT lets flats oDen ((rawW.take 191).drop 21) ((oTab.take 191).drop 21) = true :=
  aaTabStep (rawW.getD 21 []) ((rawW.take 191).drop 22) (oTab.getD 21 []) ((oTab.take 191).drop 22) aaRow21 aaTail22
private theorem aaRow20 : rowOK factT lets flats oDen (rawW.getD 20 []) ((rawW.take 191).drop 20) (oTab.getD 20 []) = true := by decide +kernel
private theorem aaTail20 : tabOK factT lets flats oDen ((rawW.take 191).drop 20) ((oTab.take 191).drop 20) = true :=
  aaTabStep (rawW.getD 20 []) ((rawW.take 191).drop 21) (oTab.getD 20 []) ((oTab.take 191).drop 21) aaRow20 aaTail21
private theorem aaRow19 : rowOK factT lets flats oDen (rawW.getD 19 []) ((rawW.take 191).drop 19) (oTab.getD 19 []) = true := by decide +kernel
private theorem aaTail19 : tabOK factT lets flats oDen ((rawW.take 191).drop 19) ((oTab.take 191).drop 19) = true :=
  aaTabStep (rawW.getD 19 []) ((rawW.take 191).drop 20) (oTab.getD 19 []) ((oTab.take 191).drop 20) aaRow19 aaTail20
private theorem aaRow18 : rowOK factT lets flats oDen (rawW.getD 18 []) ((rawW.take 191).drop 18) (oTab.getD 18 []) = true := by decide +kernel
private theorem aaTail18 : tabOK factT lets flats oDen ((rawW.take 191).drop 18) ((oTab.take 191).drop 18) = true :=
  aaTabStep (rawW.getD 18 []) ((rawW.take 191).drop 19) (oTab.getD 18 []) ((oTab.take 191).drop 19) aaRow18 aaTail19
private theorem aaRow17 : rowOK factT lets flats oDen (rawW.getD 17 []) ((rawW.take 191).drop 17) (oTab.getD 17 []) = true := by decide +kernel
private theorem aaTail17 : tabOK factT lets flats oDen ((rawW.take 191).drop 17) ((oTab.take 191).drop 17) = true :=
  aaTabStep (rawW.getD 17 []) ((rawW.take 191).drop 18) (oTab.getD 17 []) ((oTab.take 191).drop 18) aaRow17 aaTail18
private theorem aaRow16 : rowOK factT lets flats oDen (rawW.getD 16 []) ((rawW.take 191).drop 16) (oTab.getD 16 []) = true := by decide +kernel
private theorem aaTail16 : tabOK factT lets flats oDen ((rawW.take 191).drop 16) ((oTab.take 191).drop 16) = true :=
  aaTabStep (rawW.getD 16 []) ((rawW.take 191).drop 17) (oTab.getD 16 []) ((oTab.take 191).drop 17) aaRow16 aaTail17
private theorem aaRow15 : rowOK factT lets flats oDen (rawW.getD 15 []) ((rawW.take 191).drop 15) (oTab.getD 15 []) = true := by decide +kernel
private theorem aaTail15 : tabOK factT lets flats oDen ((rawW.take 191).drop 15) ((oTab.take 191).drop 15) = true :=
  aaTabStep (rawW.getD 15 []) ((rawW.take 191).drop 16) (oTab.getD 15 []) ((oTab.take 191).drop 16) aaRow15 aaTail16
private theorem aaRow14 : rowOK factT lets flats oDen (rawW.getD 14 []) ((rawW.take 191).drop 14) (oTab.getD 14 []) = true := by decide +kernel
private theorem aaTail14 : tabOK factT lets flats oDen ((rawW.take 191).drop 14) ((oTab.take 191).drop 14) = true :=
  aaTabStep (rawW.getD 14 []) ((rawW.take 191).drop 15) (oTab.getD 14 []) ((oTab.take 191).drop 15) aaRow14 aaTail15
private theorem aaRow13 : rowOK factT lets flats oDen (rawW.getD 13 []) ((rawW.take 191).drop 13) (oTab.getD 13 []) = true := by decide +kernel
private theorem aaTail13 : tabOK factT lets flats oDen ((rawW.take 191).drop 13) ((oTab.take 191).drop 13) = true :=
  aaTabStep (rawW.getD 13 []) ((rawW.take 191).drop 14) (oTab.getD 13 []) ((oTab.take 191).drop 14) aaRow13 aaTail14
private theorem aaRow12 : rowOK factT lets flats oDen (rawW.getD 12 []) ((rawW.take 191).drop 12) (oTab.getD 12 []) = true := by decide +kernel
private theorem aaTail12 : tabOK factT lets flats oDen ((rawW.take 191).drop 12) ((oTab.take 191).drop 12) = true :=
  aaTabStep (rawW.getD 12 []) ((rawW.take 191).drop 13) (oTab.getD 12 []) ((oTab.take 191).drop 13) aaRow12 aaTail13
private theorem aaRow11 : rowOK factT lets flats oDen (rawW.getD 11 []) ((rawW.take 191).drop 11) (oTab.getD 11 []) = true := by decide +kernel
private theorem aaTail11 : tabOK factT lets flats oDen ((rawW.take 191).drop 11) ((oTab.take 191).drop 11) = true :=
  aaTabStep (rawW.getD 11 []) ((rawW.take 191).drop 12) (oTab.getD 11 []) ((oTab.take 191).drop 12) aaRow11 aaTail12
private theorem aaRow10 : rowOK factT lets flats oDen (rawW.getD 10 []) ((rawW.take 191).drop 10) (oTab.getD 10 []) = true := by decide +kernel
private theorem aaTail10 : tabOK factT lets flats oDen ((rawW.take 191).drop 10) ((oTab.take 191).drop 10) = true :=
  aaTabStep (rawW.getD 10 []) ((rawW.take 191).drop 11) (oTab.getD 10 []) ((oTab.take 191).drop 11) aaRow10 aaTail11
private theorem aaRow9 : rowOK factT lets flats oDen (rawW.getD 9 []) ((rawW.take 191).drop 9) (oTab.getD 9 []) = true := by decide +kernel
private theorem aaTail9 : tabOK factT lets flats oDen ((rawW.take 191).drop 9) ((oTab.take 191).drop 9) = true :=
  aaTabStep (rawW.getD 9 []) ((rawW.take 191).drop 10) (oTab.getD 9 []) ((oTab.take 191).drop 10) aaRow9 aaTail10
private theorem aaRow8 : rowOK factT lets flats oDen (rawW.getD 8 []) ((rawW.take 191).drop 8) (oTab.getD 8 []) = true := by decide +kernel
private theorem aaTail8 : tabOK factT lets flats oDen ((rawW.take 191).drop 8) ((oTab.take 191).drop 8) = true :=
  aaTabStep (rawW.getD 8 []) ((rawW.take 191).drop 9) (oTab.getD 8 []) ((oTab.take 191).drop 9) aaRow8 aaTail9
private theorem aaRow7 : rowOK factT lets flats oDen (rawW.getD 7 []) ((rawW.take 191).drop 7) (oTab.getD 7 []) = true := by decide +kernel
private theorem aaTail7 : tabOK factT lets flats oDen ((rawW.take 191).drop 7) ((oTab.take 191).drop 7) = true :=
  aaTabStep (rawW.getD 7 []) ((rawW.take 191).drop 8) (oTab.getD 7 []) ((oTab.take 191).drop 8) aaRow7 aaTail8
private theorem aaRow6 : rowOK factT lets flats oDen (rawW.getD 6 []) ((rawW.take 191).drop 6) (oTab.getD 6 []) = true := by decide +kernel
private theorem aaTail6 : tabOK factT lets flats oDen ((rawW.take 191).drop 6) ((oTab.take 191).drop 6) = true :=
  aaTabStep (rawW.getD 6 []) ((rawW.take 191).drop 7) (oTab.getD 6 []) ((oTab.take 191).drop 7) aaRow6 aaTail7
private theorem aaRow5 : rowOK factT lets flats oDen (rawW.getD 5 []) ((rawW.take 191).drop 5) (oTab.getD 5 []) = true := by decide +kernel
private theorem aaTail5 : tabOK factT lets flats oDen ((rawW.take 191).drop 5) ((oTab.take 191).drop 5) = true :=
  aaTabStep (rawW.getD 5 []) ((rawW.take 191).drop 6) (oTab.getD 5 []) ((oTab.take 191).drop 6) aaRow5 aaTail6
private theorem aaRow4 : rowOK factT lets flats oDen (rawW.getD 4 []) ((rawW.take 191).drop 4) (oTab.getD 4 []) = true := by decide +kernel
private theorem aaTail4 : tabOK factT lets flats oDen ((rawW.take 191).drop 4) ((oTab.take 191).drop 4) = true :=
  aaTabStep (rawW.getD 4 []) ((rawW.take 191).drop 5) (oTab.getD 4 []) ((oTab.take 191).drop 5) aaRow4 aaTail5
private theorem aaRow3 : rowOK factT lets flats oDen (rawW.getD 3 []) ((rawW.take 191).drop 3) (oTab.getD 3 []) = true := by decide +kernel
private theorem aaTail3 : tabOK factT lets flats oDen ((rawW.take 191).drop 3) ((oTab.take 191).drop 3) = true :=
  aaTabStep (rawW.getD 3 []) ((rawW.take 191).drop 4) (oTab.getD 3 []) ((oTab.take 191).drop 4) aaRow3 aaTail4
private theorem aaRow2 : rowOK factT lets flats oDen (rawW.getD 2 []) ((rawW.take 191).drop 2) (oTab.getD 2 []) = true := by decide +kernel
private theorem aaTail2 : tabOK factT lets flats oDen ((rawW.take 191).drop 2) ((oTab.take 191).drop 2) = true :=
  aaTabStep (rawW.getD 2 []) ((rawW.take 191).drop 3) (oTab.getD 2 []) ((oTab.take 191).drop 3) aaRow2 aaTail3
private theorem aaRow1 : rowOK factT lets flats oDen (rawW.getD 1 []) ((rawW.take 191).drop 1) (oTab.getD 1 []) = true := by decide +kernel
private theorem aaTail1 : tabOK factT lets flats oDen ((rawW.take 191).drop 1) ((oTab.take 191).drop 1) = true :=
  aaTabStep (rawW.getD 1 []) ((rawW.take 191).drop 2) (oTab.getD 1 []) ((oTab.take 191).drop 2) aaRow1 aaTail2
private theorem aaRow0 : rowOK factT lets flats oDen (rawW.getD 0 []) ((rawW.take 191).drop 0) (oTab.getD 0 []) = true := by decide +kernel
private theorem aaTail0 : tabOK factT lets flats oDen ((rawW.take 191).drop 0) ((oTab.take 191).drop 0) = true :=
  aaTabStep (rawW.getD 0 []) ((rawW.take 191).drop 1) (oTab.getD 0 []) ((oTab.take 191).drop 1) aaRow0 aaTail1
theorem tab_check : tabOK factT lets flats oDen (rawW.take 191) (oTab.take 191) = true := aaTail0
private theorem aaTopRow24 : aaHatRowFast13 oDen (rawW.getD 24 []) (rawW.drop 191) ((oTab.getD 24 []).drop 167) = true := by decide +kernel
private theorem aaTopTail24 : aaHatRowsTop13 oDen (rawW.drop 191) 167 ((rawW.drop 24).take 1) ((oTab.drop 24).take 1) = true :=
  aaTopStep 167 (rawW.getD 24 []) ((rawW.drop 25).take 0) (oTab.getD 24 []) ((oTab.drop 25).take 0) aaTopRow24 (by rfl)
private theorem aaTopRow23 : aaHatRowFast13 oDen (rawW.getD 23 []) (rawW.drop 191) ((oTab.getD 23 []).drop 168) = true := by decide +kernel
private theorem aaTopTail23 : aaHatRowsTop13 oDen (rawW.drop 191) 168 ((rawW.drop 23).take 2) ((oTab.drop 23).take 2) = true :=
  aaTopStep 168 (rawW.getD 23 []) ((rawW.drop 24).take 1) (oTab.getD 23 []) ((oTab.drop 24).take 1) aaTopRow23 aaTopTail24
private theorem aaTopRow22 : aaHatRowFast13 oDen (rawW.getD 22 []) (rawW.drop 191) ((oTab.getD 22 []).drop 169) = true := by decide +kernel
private theorem aaTopTail22 : aaHatRowsTop13 oDen (rawW.drop 191) 169 ((rawW.drop 22).take 3) ((oTab.drop 22).take 3) = true :=
  aaTopStep 169 (rawW.getD 22 []) ((rawW.drop 23).take 2) (oTab.getD 22 []) ((oTab.drop 23).take 2) aaTopRow22 aaTopTail23
private theorem aaTopRow21 : aaHatRowFast13 oDen (rawW.getD 21 []) (rawW.drop 191) ((oTab.getD 21 []).drop 170) = true := by decide +kernel
private theorem aaTopTail21 : aaHatRowsTop13 oDen (rawW.drop 191) 170 ((rawW.drop 21).take 4) ((oTab.drop 21).take 4) = true :=
  aaTopStep 170 (rawW.getD 21 []) ((rawW.drop 22).take 3) (oTab.getD 21 []) ((oTab.drop 22).take 3) aaTopRow21 aaTopTail22
private theorem aaTopRow20 : aaHatRowFast13 oDen (rawW.getD 20 []) (rawW.drop 191) ((oTab.getD 20 []).drop 171) = true := by decide +kernel
private theorem aaTopTail20 : aaHatRowsTop13 oDen (rawW.drop 191) 171 ((rawW.drop 20).take 5) ((oTab.drop 20).take 5) = true :=
  aaTopStep 171 (rawW.getD 20 []) ((rawW.drop 21).take 4) (oTab.getD 20 []) ((oTab.drop 21).take 4) aaTopRow20 aaTopTail21
private theorem aaTopRow19 : aaHatRowFast13 oDen (rawW.getD 19 []) (rawW.drop 191) ((oTab.getD 19 []).drop 172) = true := by decide +kernel
private theorem aaTopTail19 : aaHatRowsTop13 oDen (rawW.drop 191) 172 ((rawW.drop 19).take 6) ((oTab.drop 19).take 6) = true :=
  aaTopStep 172 (rawW.getD 19 []) ((rawW.drop 20).take 5) (oTab.getD 19 []) ((oTab.drop 20).take 5) aaTopRow19 aaTopTail20
private theorem aaTopRow18 : aaHatRowFast13 oDen (rawW.getD 18 []) (rawW.drop 191) ((oTab.getD 18 []).drop 173) = true := by decide +kernel
private theorem aaTopTail18 : aaHatRowsTop13 oDen (rawW.drop 191) 173 ((rawW.drop 18).take 7) ((oTab.drop 18).take 7) = true :=
  aaTopStep 173 (rawW.getD 18 []) ((rawW.drop 19).take 6) (oTab.getD 18 []) ((oTab.drop 19).take 6) aaTopRow18 aaTopTail19
private theorem aaTopRow17 : aaHatRowFast13 oDen (rawW.getD 17 []) (rawW.drop 191) ((oTab.getD 17 []).drop 174) = true := by decide +kernel
private theorem aaTopTail17 : aaHatRowsTop13 oDen (rawW.drop 191) 174 ((rawW.drop 17).take 8) ((oTab.drop 17).take 8) = true :=
  aaTopStep 174 (rawW.getD 17 []) ((rawW.drop 18).take 7) (oTab.getD 17 []) ((oTab.drop 18).take 7) aaTopRow17 aaTopTail18
private theorem aaTopRow16 : aaHatRowFast13 oDen (rawW.getD 16 []) (rawW.drop 191) ((oTab.getD 16 []).drop 175) = true := by decide +kernel
private theorem aaTopTail16 : aaHatRowsTop13 oDen (rawW.drop 191) 175 ((rawW.drop 16).take 9) ((oTab.drop 16).take 9) = true :=
  aaTopStep 175 (rawW.getD 16 []) ((rawW.drop 17).take 8) (oTab.getD 16 []) ((oTab.drop 17).take 8) aaTopRow16 aaTopTail17
private theorem aaTopRow15 : aaHatRowFast13 oDen (rawW.getD 15 []) (rawW.drop 191) ((oTab.getD 15 []).drop 176) = true := by decide +kernel
private theorem aaTopTail15 : aaHatRowsTop13 oDen (rawW.drop 191) 176 ((rawW.drop 15).take 10) ((oTab.drop 15).take 10) = true :=
  aaTopStep 176 (rawW.getD 15 []) ((rawW.drop 16).take 9) (oTab.getD 15 []) ((oTab.drop 16).take 9) aaTopRow15 aaTopTail16
private theorem aaTopRow34 : aaHatRowFast13 oDen (rawW.getD 34 []) (rawW.drop 191) ((oTab.getD 34 []).drop 157) = true := by decide +kernel
private theorem aaTopTail34 : aaHatRowsTop13 oDen (rawW.drop 191) 157 ((rawW.drop 34).take 1) ((oTab.drop 34).take 1) = true :=
  aaTopStep 157 (rawW.getD 34 []) ((rawW.drop 35).take 0) (oTab.getD 34 []) ((oTab.drop 35).take 0) aaTopRow34 (by rfl)
private theorem aaTopRow33 : aaHatRowFast13 oDen (rawW.getD 33 []) (rawW.drop 191) ((oTab.getD 33 []).drop 158) = true := by decide +kernel
private theorem aaTopTail33 : aaHatRowsTop13 oDen (rawW.drop 191) 158 ((rawW.drop 33).take 2) ((oTab.drop 33).take 2) = true :=
  aaTopStep 158 (rawW.getD 33 []) ((rawW.drop 34).take 1) (oTab.getD 33 []) ((oTab.drop 34).take 1) aaTopRow33 aaTopTail34
private theorem aaTopRow32 : aaHatRowFast13 oDen (rawW.getD 32 []) (rawW.drop 191) ((oTab.getD 32 []).drop 159) = true := by decide +kernel
private theorem aaTopTail32 : aaHatRowsTop13 oDen (rawW.drop 191) 159 ((rawW.drop 32).take 3) ((oTab.drop 32).take 3) = true :=
  aaTopStep 159 (rawW.getD 32 []) ((rawW.drop 33).take 2) (oTab.getD 32 []) ((oTab.drop 33).take 2) aaTopRow32 aaTopTail33
private theorem aaTopRow31 : aaHatRowFast13 oDen (rawW.getD 31 []) (rawW.drop 191) ((oTab.getD 31 []).drop 160) = true := by decide +kernel
private theorem aaTopTail31 : aaHatRowsTop13 oDen (rawW.drop 191) 160 ((rawW.drop 31).take 4) ((oTab.drop 31).take 4) = true :=
  aaTopStep 160 (rawW.getD 31 []) ((rawW.drop 32).take 3) (oTab.getD 31 []) ((oTab.drop 32).take 3) aaTopRow31 aaTopTail32
private theorem aaTopRow30 : aaHatRowFast13 oDen (rawW.getD 30 []) (rawW.drop 191) ((oTab.getD 30 []).drop 161) = true := by decide +kernel
private theorem aaTopTail30 : aaHatRowsTop13 oDen (rawW.drop 191) 161 ((rawW.drop 30).take 5) ((oTab.drop 30).take 5) = true :=
  aaTopStep 161 (rawW.getD 30 []) ((rawW.drop 31).take 4) (oTab.getD 30 []) ((oTab.drop 31).take 4) aaTopRow30 aaTopTail31
private theorem aaTopRow29 : aaHatRowFast13 oDen (rawW.getD 29 []) (rawW.drop 191) ((oTab.getD 29 []).drop 162) = true := by decide +kernel
private theorem aaTopTail29 : aaHatRowsTop13 oDen (rawW.drop 191) 162 ((rawW.drop 29).take 6) ((oTab.drop 29).take 6) = true :=
  aaTopStep 162 (rawW.getD 29 []) ((rawW.drop 30).take 5) (oTab.getD 29 []) ((oTab.drop 30).take 5) aaTopRow29 aaTopTail30
private theorem aaTopRow28 : aaHatRowFast13 oDen (rawW.getD 28 []) (rawW.drop 191) ((oTab.getD 28 []).drop 163) = true := by decide +kernel
private theorem aaTopTail28 : aaHatRowsTop13 oDen (rawW.drop 191) 163 ((rawW.drop 28).take 7) ((oTab.drop 28).take 7) = true :=
  aaTopStep 163 (rawW.getD 28 []) ((rawW.drop 29).take 6) (oTab.getD 28 []) ((oTab.drop 29).take 6) aaTopRow28 aaTopTail29
private theorem aaTopRow27 : aaHatRowFast13 oDen (rawW.getD 27 []) (rawW.drop 191) ((oTab.getD 27 []).drop 164) = true := by decide +kernel
private theorem aaTopTail27 : aaHatRowsTop13 oDen (rawW.drop 191) 164 ((rawW.drop 27).take 8) ((oTab.drop 27).take 8) = true :=
  aaTopStep 164 (rawW.getD 27 []) ((rawW.drop 28).take 7) (oTab.getD 27 []) ((oTab.drop 28).take 7) aaTopRow27 aaTopTail28
private theorem aaTopRow26 : aaHatRowFast13 oDen (rawW.getD 26 []) (rawW.drop 191) ((oTab.getD 26 []).drop 165) = true := by decide +kernel
private theorem aaTopTail26 : aaHatRowsTop13 oDen (rawW.drop 191) 165 ((rawW.drop 26).take 9) ((oTab.drop 26).take 9) = true :=
  aaTopStep 165 (rawW.getD 26 []) ((rawW.drop 27).take 8) (oTab.getD 26 []) ((oTab.drop 27).take 8) aaTopRow26 aaTopTail27
private theorem aaTopRow25 : aaHatRowFast13 oDen (rawW.getD 25 []) (rawW.drop 191) ((oTab.getD 25 []).drop 166) = true := by decide +kernel
private theorem aaTopTail25 : aaHatRowsTop13 oDen (rawW.drop 191) 166 ((rawW.drop 25).take 10) ((oTab.drop 25).take 10) = true :=
  aaTopStep 166 (rawW.getD 25 []) ((rawW.drop 26).take 9) (oTab.getD 25 []) ((oTab.drop 26).take 9) aaTopRow25 aaTopTail26
private theorem aaTopRow44 : aaHatRowFast13 oDen (rawW.getD 44 []) (rawW.drop 191) ((oTab.getD 44 []).drop 147) = true := by decide +kernel
private theorem aaTopTail44 : aaHatRowsTop13 oDen (rawW.drop 191) 147 ((rawW.drop 44).take 1) ((oTab.drop 44).take 1) = true :=
  aaTopStep 147 (rawW.getD 44 []) ((rawW.drop 45).take 0) (oTab.getD 44 []) ((oTab.drop 45).take 0) aaTopRow44 (by rfl)
private theorem aaTopRow43 : aaHatRowFast13 oDen (rawW.getD 43 []) (rawW.drop 191) ((oTab.getD 43 []).drop 148) = true := by decide +kernel
private theorem aaTopTail43 : aaHatRowsTop13 oDen (rawW.drop 191) 148 ((rawW.drop 43).take 2) ((oTab.drop 43).take 2) = true :=
  aaTopStep 148 (rawW.getD 43 []) ((rawW.drop 44).take 1) (oTab.getD 43 []) ((oTab.drop 44).take 1) aaTopRow43 aaTopTail44
private theorem aaTopRow42 : aaHatRowFast13 oDen (rawW.getD 42 []) (rawW.drop 191) ((oTab.getD 42 []).drop 149) = true := by decide +kernel
private theorem aaTopTail42 : aaHatRowsTop13 oDen (rawW.drop 191) 149 ((rawW.drop 42).take 3) ((oTab.drop 42).take 3) = true :=
  aaTopStep 149 (rawW.getD 42 []) ((rawW.drop 43).take 2) (oTab.getD 42 []) ((oTab.drop 43).take 2) aaTopRow42 aaTopTail43
private theorem aaTopRow41 : aaHatRowFast13 oDen (rawW.getD 41 []) (rawW.drop 191) ((oTab.getD 41 []).drop 150) = true := by decide +kernel
private theorem aaTopTail41 : aaHatRowsTop13 oDen (rawW.drop 191) 150 ((rawW.drop 41).take 4) ((oTab.drop 41).take 4) = true :=
  aaTopStep 150 (rawW.getD 41 []) ((rawW.drop 42).take 3) (oTab.getD 41 []) ((oTab.drop 42).take 3) aaTopRow41 aaTopTail42
private theorem aaTopRow40 : aaHatRowFast13 oDen (rawW.getD 40 []) (rawW.drop 191) ((oTab.getD 40 []).drop 151) = true := by decide +kernel
private theorem aaTopTail40 : aaHatRowsTop13 oDen (rawW.drop 191) 151 ((rawW.drop 40).take 5) ((oTab.drop 40).take 5) = true :=
  aaTopStep 151 (rawW.getD 40 []) ((rawW.drop 41).take 4) (oTab.getD 40 []) ((oTab.drop 41).take 4) aaTopRow40 aaTopTail41
private theorem aaTopRow39 : aaHatRowFast13 oDen (rawW.getD 39 []) (rawW.drop 191) ((oTab.getD 39 []).drop 152) = true := by decide +kernel
private theorem aaTopTail39 : aaHatRowsTop13 oDen (rawW.drop 191) 152 ((rawW.drop 39).take 6) ((oTab.drop 39).take 6) = true :=
  aaTopStep 152 (rawW.getD 39 []) ((rawW.drop 40).take 5) (oTab.getD 39 []) ((oTab.drop 40).take 5) aaTopRow39 aaTopTail40
private theorem aaTopRow38 : aaHatRowFast13 oDen (rawW.getD 38 []) (rawW.drop 191) ((oTab.getD 38 []).drop 153) = true := by decide +kernel
private theorem aaTopTail38 : aaHatRowsTop13 oDen (rawW.drop 191) 153 ((rawW.drop 38).take 7) ((oTab.drop 38).take 7) = true :=
  aaTopStep 153 (rawW.getD 38 []) ((rawW.drop 39).take 6) (oTab.getD 38 []) ((oTab.drop 39).take 6) aaTopRow38 aaTopTail39
private theorem aaTopRow37 : aaHatRowFast13 oDen (rawW.getD 37 []) (rawW.drop 191) ((oTab.getD 37 []).drop 154) = true := by decide +kernel
private theorem aaTopTail37 : aaHatRowsTop13 oDen (rawW.drop 191) 154 ((rawW.drop 37).take 8) ((oTab.drop 37).take 8) = true :=
  aaTopStep 154 (rawW.getD 37 []) ((rawW.drop 38).take 7) (oTab.getD 37 []) ((oTab.drop 38).take 7) aaTopRow37 aaTopTail38
private theorem aaTopRow36 : aaHatRowFast13 oDen (rawW.getD 36 []) (rawW.drop 191) ((oTab.getD 36 []).drop 155) = true := by decide +kernel
private theorem aaTopTail36 : aaHatRowsTop13 oDen (rawW.drop 191) 155 ((rawW.drop 36).take 9) ((oTab.drop 36).take 9) = true :=
  aaTopStep 155 (rawW.getD 36 []) ((rawW.drop 37).take 8) (oTab.getD 36 []) ((oTab.drop 37).take 8) aaTopRow36 aaTopTail37
private theorem aaTopRow35 : aaHatRowFast13 oDen (rawW.getD 35 []) (rawW.drop 191) ((oTab.getD 35 []).drop 156) = true := by decide +kernel
private theorem aaTopTail35 : aaHatRowsTop13 oDen (rawW.drop 191) 156 ((rawW.drop 35).take 10) ((oTab.drop 35).take 10) = true :=
  aaTopStep 156 (rawW.getD 35 []) ((rawW.drop 36).take 9) (oTab.getD 35 []) ((oTab.drop 36).take 9) aaTopRow35 aaTopTail36
private theorem aaBotRow204 : aaHatRowFast13 oDen (rawW.getD 204 []) (rawW.drop 204) (oTab.getD 204 []) = true := by decide +kernel
private theorem aaBotTail204 : aaHatRowsBotN13 oDen 1 (rawW.drop 204) (oTab.drop 204) = true :=
  aaBottomStep 0 (rawW.getD 204 []) (rawW.drop 205) (oTab.getD 204 []) (oTab.drop 205) aaBotRow204 (by rfl)
private theorem aaBotRow203 : aaHatRowFast13 oDen (rawW.getD 203 []) (rawW.drop 203) (oTab.getD 203 []) = true := by decide +kernel
private theorem aaBotTail203 : aaHatRowsBotN13 oDen 2 (rawW.drop 203) (oTab.drop 203) = true :=
  aaBottomStep 1 (rawW.getD 203 []) (rawW.drop 204) (oTab.getD 203 []) (oTab.drop 204) aaBotRow203 aaBotTail204
private theorem aaBotRow202 : aaHatRowFast13 oDen (rawW.getD 202 []) (rawW.drop 202) (oTab.getD 202 []) = true := by decide +kernel
private theorem aaBotTail202 : aaHatRowsBotN13 oDen 3 (rawW.drop 202) (oTab.drop 202) = true :=
  aaBottomStep 2 (rawW.getD 202 []) (rawW.drop 203) (oTab.getD 202 []) (oTab.drop 203) aaBotRow202 aaBotTail203
private theorem aaBotRow201 : aaHatRowFast13 oDen (rawW.getD 201 []) (rawW.drop 201) (oTab.getD 201 []) = true := by decide +kernel
private theorem aaBotTail201 : aaHatRowsBotN13 oDen 4 (rawW.drop 201) (oTab.drop 201) = true :=
  aaBottomStep 3 (rawW.getD 201 []) (rawW.drop 202) (oTab.getD 201 []) (oTab.drop 202) aaBotRow201 aaBotTail202
private theorem aaBotRow200 : aaHatRowFast13 oDen (rawW.getD 200 []) (rawW.drop 200) (oTab.getD 200 []) = true := by decide +kernel
private theorem aaBotTail200 : aaHatRowsBotN13 oDen 5 (rawW.drop 200) (oTab.drop 200) = true :=
  aaBottomStep 4 (rawW.getD 200 []) (rawW.drop 201) (oTab.getD 200 []) (oTab.drop 201) aaBotRow200 aaBotTail201
private theorem aaBotRow199 : aaHatRowFast13 oDen (rawW.getD 199 []) (rawW.drop 199) (oTab.getD 199 []) = true := by decide +kernel
private theorem aaBotTail199 : aaHatRowsBotN13 oDen 6 (rawW.drop 199) (oTab.drop 199) = true :=
  aaBottomStep 5 (rawW.getD 199 []) (rawW.drop 200) (oTab.getD 199 []) (oTab.drop 200) aaBotRow199 aaBotTail200
private theorem aaBotRow198 : aaHatRowFast13 oDen (rawW.getD 198 []) (rawW.drop 198) (oTab.getD 198 []) = true := by decide +kernel
private theorem aaBotTail198 : aaHatRowsBotN13 oDen 7 (rawW.drop 198) (oTab.drop 198) = true :=
  aaBottomStep 6 (rawW.getD 198 []) (rawW.drop 199) (oTab.getD 198 []) (oTab.drop 199) aaBotRow198 aaBotTail199
private theorem aaBotRow197 : aaHatRowFast13 oDen (rawW.getD 197 []) (rawW.drop 197) (oTab.getD 197 []) = true := by decide +kernel
private theorem aaBotTail197 : aaHatRowsBotN13 oDen 8 (rawW.drop 197) (oTab.drop 197) = true :=
  aaBottomStep 7 (rawW.getD 197 []) (rawW.drop 198) (oTab.getD 197 []) (oTab.drop 198) aaBotRow197 aaBotTail198
private theorem aaBotRow196 : aaHatRowFast13 oDen (rawW.getD 196 []) (rawW.drop 196) (oTab.getD 196 []) = true := by decide +kernel
private theorem aaBotTail196 : aaHatRowsBotN13 oDen 9 (rawW.drop 196) (oTab.drop 196) = true :=
  aaBottomStep 8 (rawW.getD 196 []) (rawW.drop 197) (oTab.getD 196 []) (oTab.drop 197) aaBotRow196 aaBotTail197
private theorem aaBotRow195 : aaHatRowFast13 oDen (rawW.getD 195 []) (rawW.drop 195) (oTab.getD 195 []) = true := by decide +kernel
private theorem aaBotTail195 : aaHatRowsBotN13 oDen 10 (rawW.drop 195) (oTab.drop 195) = true :=
  aaBottomStep 9 (rawW.getD 195 []) (rawW.drop 196) (oTab.getD 195 []) (oTab.drop 196) aaBotRow195 aaBotTail196
private theorem aaBotRow194 : aaHatRowFast13 oDen (rawW.getD 194 []) (rawW.drop 194) (oTab.getD 194 []) = true := by decide +kernel
private theorem aaBotTail194 : aaHatRowsBotN13 oDen 11 (rawW.drop 194) (oTab.drop 194) = true :=
  aaBottomStep 10 (rawW.getD 194 []) (rawW.drop 195) (oTab.getD 194 []) (oTab.drop 195) aaBotRow194 aaBotTail195
private theorem aaBotRow193 : aaHatRowFast13 oDen (rawW.getD 193 []) (rawW.drop 193) (oTab.getD 193 []) = true := by decide +kernel
private theorem aaBotTail193 : aaHatRowsBotN13 oDen 12 (rawW.drop 193) (oTab.drop 193) = true :=
  aaBottomStep 11 (rawW.getD 193 []) (rawW.drop 194) (oTab.getD 193 []) (oTab.drop 194) aaBotRow193 aaBotTail194
private theorem aaBotRow192 : aaHatRowFast13 oDen (rawW.getD 192 []) (rawW.drop 192) (oTab.getD 192 []) = true := by decide +kernel
private theorem aaBotTail192 : aaHatRowsBotN13 oDen 13 (rawW.drop 192) (oTab.drop 192) = true :=
  aaBottomStep 12 (rawW.getD 192 []) (rawW.drop 193) (oTab.getD 192 []) (oTab.drop 193) aaBotRow192 aaBotTail193
private theorem aaBotRow191 : aaHatRowFast13 oDen (rawW.getD 191 []) (rawW.drop 191) (oTab.getD 191 []) = true := by decide +kernel
private theorem aaBotTail191 : aaHatRowsBotN13 oDen 14 (rawW.drop 191) (oTab.drop 191) = true :=
  aaBottomStep 13 (rawW.getD 191 []) (rawW.drop 192) (oTab.getD 191 []) (oTab.drop 192) aaBotRow191 aaBotTail192
private theorem aaBotRow226 : aaHatRowFast13 oDen (rawW.getD 226 []) (rawW.drop 226) (oTab.getD 226 []) = true := by decide +kernel
private theorem aaBotTail226 : aaHatRowsBotN13 oDen 1 (rawW.drop 226) (oTab.drop 226) = true :=
  aaBottomStep 0 (rawW.getD 226 []) (rawW.drop 227) (oTab.getD 226 []) (oTab.drop 227) aaBotRow226 (by rfl)
private theorem aaBotRow225 : aaHatRowFast13 oDen (rawW.getD 225 []) (rawW.drop 225) (oTab.getD 225 []) = true := by decide +kernel
private theorem aaBotTail225 : aaHatRowsBotN13 oDen 2 (rawW.drop 225) (oTab.drop 225) = true :=
  aaBottomStep 1 (rawW.getD 225 []) (rawW.drop 226) (oTab.getD 225 []) (oTab.drop 226) aaBotRow225 aaBotTail226
private theorem aaBotRow224 : aaHatRowFast13 oDen (rawW.getD 224 []) (rawW.drop 224) (oTab.getD 224 []) = true := by decide +kernel
private theorem aaBotTail224 : aaHatRowsBotN13 oDen 3 (rawW.drop 224) (oTab.drop 224) = true :=
  aaBottomStep 2 (rawW.getD 224 []) (rawW.drop 225) (oTab.getD 224 []) (oTab.drop 225) aaBotRow224 aaBotTail225
private theorem aaBotRow223 : aaHatRowFast13 oDen (rawW.getD 223 []) (rawW.drop 223) (oTab.getD 223 []) = true := by decide +kernel
private theorem aaBotTail223 : aaHatRowsBotN13 oDen 4 (rawW.drop 223) (oTab.drop 223) = true :=
  aaBottomStep 3 (rawW.getD 223 []) (rawW.drop 224) (oTab.getD 223 []) (oTab.drop 224) aaBotRow223 aaBotTail224
private theorem aaBotRow222 : aaHatRowFast13 oDen (rawW.getD 222 []) (rawW.drop 222) (oTab.getD 222 []) = true := by decide +kernel
private theorem aaBotTail222 : aaHatRowsBotN13 oDen 5 (rawW.drop 222) (oTab.drop 222) = true :=
  aaBottomStep 4 (rawW.getD 222 []) (rawW.drop 223) (oTab.getD 222 []) (oTab.drop 223) aaBotRow222 aaBotTail223
private theorem aaBotRow221 : aaHatRowFast13 oDen (rawW.getD 221 []) (rawW.drop 221) (oTab.getD 221 []) = true := by decide +kernel
private theorem aaBotTail221 : aaHatRowsBotN13 oDen 6 (rawW.drop 221) (oTab.drop 221) = true :=
  aaBottomStep 5 (rawW.getD 221 []) (rawW.drop 222) (oTab.getD 221 []) (oTab.drop 222) aaBotRow221 aaBotTail222
private theorem aaBotRow220 : aaHatRowFast13 oDen (rawW.getD 220 []) (rawW.drop 220) (oTab.getD 220 []) = true := by decide +kernel
private theorem aaBotTail220 : aaHatRowsBotN13 oDen 7 (rawW.drop 220) (oTab.drop 220) = true :=
  aaBottomStep 6 (rawW.getD 220 []) (rawW.drop 221) (oTab.getD 220 []) (oTab.drop 221) aaBotRow220 aaBotTail221
private theorem aaBotRow219 : aaHatRowFast13 oDen (rawW.getD 219 []) (rawW.drop 219) (oTab.getD 219 []) = true := by decide +kernel
private theorem aaBotTail219 : aaHatRowsBotN13 oDen 8 (rawW.drop 219) (oTab.drop 219) = true :=
  aaBottomStep 7 (rawW.getD 219 []) (rawW.drop 220) (oTab.getD 219 []) (oTab.drop 220) aaBotRow219 aaBotTail220
private theorem aaBotRow218 : aaHatRowFast13 oDen (rawW.getD 218 []) (rawW.drop 218) (oTab.getD 218 []) = true := by decide +kernel
private theorem aaBotTail218 : aaHatRowsBotN13 oDen 9 (rawW.drop 218) (oTab.drop 218) = true :=
  aaBottomStep 8 (rawW.getD 218 []) (rawW.drop 219) (oTab.getD 218 []) (oTab.drop 219) aaBotRow218 aaBotTail219
private theorem aaBotRow217 : aaHatRowFast13 oDen (rawW.getD 217 []) (rawW.drop 217) (oTab.getD 217 []) = true := by decide +kernel
private theorem aaBotTail217 : aaHatRowsBotN13 oDen 10 (rawW.drop 217) (oTab.drop 217) = true :=
  aaBottomStep 9 (rawW.getD 217 []) (rawW.drop 218) (oTab.getD 217 []) (oTab.drop 218) aaBotRow217 aaBotTail218
private theorem aaBotRow216 : aaHatRowFast13 oDen (rawW.getD 216 []) (rawW.drop 216) (oTab.getD 216 []) = true := by decide +kernel
private theorem aaBotTail216 : aaHatRowsBotN13 oDen 11 (rawW.drop 216) (oTab.drop 216) = true :=
  aaBottomStep 10 (rawW.getD 216 []) (rawW.drop 217) (oTab.getD 216 []) (oTab.drop 217) aaBotRow216 aaBotTail217
private theorem aaBotRow215 : aaHatRowFast13 oDen (rawW.getD 215 []) (rawW.drop 215) (oTab.getD 215 []) = true := by decide +kernel
private theorem aaBotTail215 : aaHatRowsBotN13 oDen 12 (rawW.drop 215) (oTab.drop 215) = true :=
  aaBottomStep 11 (rawW.getD 215 []) (rawW.drop 216) (oTab.getD 215 []) (oTab.drop 216) aaBotRow215 aaBotTail216
private theorem aaBotRow214 : aaHatRowFast13 oDen (rawW.getD 214 []) (rawW.drop 214) (oTab.getD 214 []) = true := by decide +kernel
private theorem aaBotTail214 : aaHatRowsBotN13 oDen 13 (rawW.drop 214) (oTab.drop 214) = true :=
  aaBottomStep 12 (rawW.getD 214 []) (rawW.drop 215) (oTab.getD 214 []) (oTab.drop 215) aaBotRow214 aaBotTail215
private theorem aaBotRow213 : aaHatRowFast13 oDen (rawW.getD 213 []) (rawW.drop 213) (oTab.getD 213 []) = true := by decide +kernel
private theorem aaBotTail213 : aaHatRowsBotN13 oDen 14 (rawW.drop 213) (oTab.drop 213) = true :=
  aaBottomStep 13 (rawW.getD 213 []) (rawW.drop 214) (oTab.getD 213 []) (oTab.drop 214) aaBotRow213 aaBotTail214
private theorem aaBotRow212 : aaHatRowFast13 oDen (rawW.getD 212 []) (rawW.drop 212) (oTab.getD 212 []) = true := by decide +kernel
private theorem aaBotTail212 : aaHatRowsBotN13 oDen 15 (rawW.drop 212) (oTab.drop 212) = true :=
  aaBottomStep 14 (rawW.getD 212 []) (rawW.drop 213) (oTab.getD 212 []) (oTab.drop 213) aaBotRow212 aaBotTail213
private theorem aaBotRow211 : aaHatRowFast13 oDen (rawW.getD 211 []) (rawW.drop 211) (oTab.getD 211 []) = true := by decide +kernel
private theorem aaBotTail211 : aaHatRowsBotN13 oDen 16 (rawW.drop 211) (oTab.drop 211) = true :=
  aaBottomStep 15 (rawW.getD 211 []) (rawW.drop 212) (oTab.getD 211 []) (oTab.drop 212) aaBotRow211 aaBotTail212
private theorem aaBotRow210 : aaHatRowFast13 oDen (rawW.getD 210 []) (rawW.drop 210) (oTab.getD 210 []) = true := by decide +kernel
private theorem aaBotTail210 : aaHatRowsBotN13 oDen 17 (rawW.drop 210) (oTab.drop 210) = true :=
  aaBottomStep 16 (rawW.getD 210 []) (rawW.drop 211) (oTab.getD 210 []) (oTab.drop 211) aaBotRow210 aaBotTail211
private theorem aaBotRow209 : aaHatRowFast13 oDen (rawW.getD 209 []) (rawW.drop 209) (oTab.getD 209 []) = true := by decide +kernel
private theorem aaBotTail209 : aaHatRowsBotN13 oDen 18 (rawW.drop 209) (oTab.drop 209) = true :=
  aaBottomStep 17 (rawW.getD 209 []) (rawW.drop 210) (oTab.getD 209 []) (oTab.drop 210) aaBotRow209 aaBotTail210
private theorem aaBotRow208 : aaHatRowFast13 oDen (rawW.getD 208 []) (rawW.drop 208) (oTab.getD 208 []) = true := by decide +kernel
private theorem aaBotTail208 : aaHatRowsBotN13 oDen 19 (rawW.drop 208) (oTab.drop 208) = true :=
  aaBottomStep 18 (rawW.getD 208 []) (rawW.drop 209) (oTab.getD 208 []) (oTab.drop 209) aaBotRow208 aaBotTail209
private theorem aaBotRow207 : aaHatRowFast13 oDen (rawW.getD 207 []) (rawW.drop 207) (oTab.getD 207 []) = true := by decide +kernel
private theorem aaBotTail207 : aaHatRowsBotN13 oDen 20 (rawW.drop 207) (oTab.drop 207) = true :=
  aaBottomStep 19 (rawW.getD 207 []) (rawW.drop 208) (oTab.getD 207 []) (oTab.drop 208) aaBotRow207 aaBotTail208
private theorem aaBotRow206 : aaHatRowFast13 oDen (rawW.getD 206 []) (rawW.drop 206) (oTab.getD 206 []) = true := by decide +kernel
private theorem aaBotTail206 : aaHatRowsBotN13 oDen 21 (rawW.drop 206) (oTab.drop 206) = true :=
  aaBottomStep 20 (rawW.getD 206 []) (rawW.drop 207) (oTab.getD 206 []) (oTab.drop 207) aaBotRow206 aaBotTail207
private theorem aaBotRow205 : aaHatRowFast13 oDen (rawW.getD 205 []) (rawW.drop 205) (oTab.getD 205 []) = true := by decide +kernel
private theorem aaBotTail205 : aaHatRowsBotN13 oDen 22 (rawW.drop 205) (oTab.drop 205) = true :=
  aaBottomStep 21 (rawW.getD 205 []) (rawW.drop 206) (oTab.getD 205 []) (oTab.drop 206) aaBotRow205 aaBotTail206
theorem aah_top1 : aaHatRowsTop oDen (rawW.drop 191) 176 ((rawW.drop 15).take 10) ((oTab.drop 15).take 10) = true := by
  rw [← top13_eq]
  exact aaTopTail15
theorem aah_top2 : aaHatRowsTop oDen (rawW.drop 191) 166 ((rawW.drop 25).take 10) ((oTab.drop 25).take 10) = true := by
  rw [← top13_eq]
  exact aaTopTail25
theorem aah_top3 : aaHatRowsTop oDen (rawW.drop 191) 156 ((rawW.drop 35).take 10) ((oTab.drop 35).take 10) = true := by
  rw [← top13_eq]
  exact aaTopTail35
theorem aah_bot1 : aaHatRowsBotN oDen 14 (rawW.drop 191) (oTab.drop 191) = true := by
  rw [← bottom13_eq]
  exact aaBotTail191
theorem aah_bot2 : aaHatRowsBotN oDen 22 (rawW.drop 205) (oTab.drop 205) = true := by
  rw [← bottom13_eq]
  exact aaBotTail205
private theorem getD_take_lt_m {α : Type*} (l : List α) (n k : ℕ) (d : α) (hk : k < n) :
    (l.take n).getD k d = l.getD k d := by
  induction l generalizing n k with
  | nil => simp
  | cons _ xs ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases k with
      | zero => rfl
      | succ k => exact ih n k (by omega)
private theorem getD_drop_eq_m {α : Type*} : ∀ (l : List α) (s k : ℕ) (d : α),
    (l.drop s).getD k d = l.getD (s + k) d
  | [], _, _, _ => by simp
  | _ :: _, 0, _, _ => by simp
  | _ :: xs, s + 1, k, d => by
    simp only [List.drop_succ_cons, Nat.succ_add, List.getD_cons_succ, getD_drop_eq_m xs s k d]
theorem aaHat_fast_entry {i j : ℕ} (hij : i ≤ j) (hj1 : 191 ≤ j) (hj2 : j < 227)
    (ha : isJ (rawW.getD i []) = false) :
    pairHatOKFast oDen (rawW.getD i []) (rawW.getD j []) ((oTab.getD i []).getD (j - i) (0, 0)) = true := by
  have hhat_len : (rawW.drop 191).length = 36 := by rw [List.length_drop, rawW_length]
  by_cases h15 : i < 15
  · have hk := List.all_eq_true.mp aaHat_lowJ i (List.mem_range.mpr h15)
    rw [isJbC_eq, ha] at hk; cases hk
  by_cases h25 : i < 25
  · have hlen : ((rawW.drop 15).take 10).length = 10 := by
      rw [List.length_take, List.length_drop, rawW_length]; decide
    have h := aaHatRowsTop_spec oDen (rawW.drop 191) 176 ((rawW.drop 15).take 10) ((oTab.drop 15).take 10)
      (by omega) aah_top1 (i - 15) (by omega) (j - 191) (by omega)
    rw [getD_take_lt_m _ 10 (i - 15) [] (by omega), getD_drop_eq_m, getD_drop_eq_m,
      getD_take_lt_m _ 10 (i - 15) [] (by omega), getD_drop_eq_m] at h
    simpa only [show 15 + (i - 15) = i by omega, show 191 + (j - 191) = j by omega,
      show 176 - (i - 15) + (j - 191) = j - i by omega] using h
  by_cases h35 : i < 35
  · have hlen : ((rawW.drop 25).take 10).length = 10 := by
      rw [List.length_take, List.length_drop, rawW_length]; decide
    have h := aaHatRowsTop_spec oDen (rawW.drop 191) 166 ((rawW.drop 25).take 10) ((oTab.drop 25).take 10)
      (by omega) aah_top2 (i - 25) (by omega) (j - 191) (by omega)
    rw [getD_take_lt_m _ 10 (i - 25) [] (by omega), getD_drop_eq_m, getD_drop_eq_m,
      getD_take_lt_m _ 10 (i - 25) [] (by omega), getD_drop_eq_m] at h
    simpa only [show 25 + (i - 25) = i by omega, show 191 + (j - 191) = j by omega,
      show 166 - (i - 25) + (j - 191) = j - i by omega] using h
  by_cases h45 : i < 45
  · have hlen : ((rawW.drop 35).take 10).length = 10 := by
      rw [List.length_take, List.length_drop, rawW_length]; decide
    have h := aaHatRowsTop_spec oDen (rawW.drop 191) 156 ((rawW.drop 35).take 10) ((oTab.drop 35).take 10)
      (by omega) aah_top3 (i - 35) (by omega) (j - 191) (by omega)
    rw [getD_take_lt_m _ 10 (i - 35) [] (by omega), getD_drop_eq_m, getD_drop_eq_m,
      getD_take_lt_m _ 10 (i - 35) [] (by omega), getD_drop_eq_m] at h
    simpa only [show 35 + (i - 35) = i by omega, show 191 + (j - 191) = j by omega,
      show 156 - (i - 35) + (j - 191) = j - i by omega] using h
  by_cases h191 : i < 191
  · have hk := List.all_eq_true.mp aaHat_midJ (i - 45) (List.mem_range.mpr (by omega))
    rw [show 45 + (i - 45) = i by omega, isJbC_eq, ha] at hk; cases hk
  by_cases h205 : i < 205
  · have h := aaHatRowsBotN_spec oDen 14 (rawW.drop 191) (oTab.drop 191) aah_bot1
      (i - 191) (by omega) (j - i) (by omega)
    rw [getD_drop_eq_m, getD_drop_eq_m, getD_drop_eq_m] at h
    simpa only [show 191 + (i - 191) = i by omega,
      show 191 + (i - 191 + (j - i)) = j by omega] using h
  · have hlen205 : (rawW.drop 205).length = 22 := by rw [List.length_drop, rawW_length]
    have h := aaHatRowsBotN_spec oDen 22 (rawW.drop 205) (oTab.drop 205) aah_bot2
      (i - 205) (by omega) (j - i) (by omega)
    rw [getD_drop_eq_m, getD_drop_eq_m, getD_drop_eq_m] at h
    simpa only [show 205 + (i - 205) = i by omega,
      show 205 + (i - 205 + (j - i)) = j by omega] using h
end Distinct67.WPF.MAA
end Src_Distinct67_WPF_MomAASCheck
section Src_Distinct67_WPF_MomAASound
namespace Distinct67.WPF.MAA
open Distinct67.WPF.Raw
theorem hdE_eq (row : List (ℤ × ℕ)) : hdE row = row.getD 0 (0, 0) := by cases row <;> rfl
theorem tlE_getD (row : List (ℤ × ℕ)) (k : ℕ) : (tlE row).getD k (0, 0) = row.getD (k + 1) (0, 0) := by
  cases row <;> simp [tlE]
theorem hdR_eq (rows : List (List (ℤ × ℕ))) : hdR rows = rows.getD 0 [] := by cases rows <;> rfl
theorem tlR_getD (rows : List (List (ℤ × ℕ))) (k : ℕ) : (tlR rows).getD k [] = rows.getD (k + 1) [] := by
  cases rows <;> simp [tlR]
theorem rowOK_spec (FT : ℕ) (lets flats : List LD) (D : ℕ) (w : List ℕ) :
    ∀ (ws : List (List ℕ)) (row : List (ℤ × ℕ)), rowOK FT lets flats D w ws row = true →
      ∀ k, k < ws.length →
        (isJb w || isJb (ws.getD k []) || pairOK FT lets flats D w (ws.getD k []) (row.getD k (0, 0))) = true := by
  intro ws
  induction ws with
  | nil => intro row _ k hk; simp at hk
  | cons w' ws ih =>
    intro row h k hk
    have h' : ((isJb w || isJb w' || pairOK FT lets flats D w w' (hdE row)) &&
        rowOK FT lets flats D w ws (tlE row)) = true := h
    rw [Bool.and_eq_true] at h'
    cases k with
    | zero => simpa [hdE_eq] using h'.1
    | succ k =>
      have := ih (tlE row) h'.2 k (by simpa using hk)
      rw [tlE_getD] at this
      simpa using this
theorem tabOK_spec (FT : ℕ) (lets flats : List LD) (D : ℕ) :
    ∀ (ws : List (List ℕ)) (rows : List (List (ℤ × ℕ))), tabOK FT lets flats D ws rows = true →
      ∀ i k, i + k < ws.length →
        (isJb (ws.getD i []) || isJb (ws.getD (i + k) []) ||
          pairOK FT lets flats D (ws.getD i []) (ws.getD (i + k) []) ((rows.getD i []).getD k (0, 0))) = true := by
  intro ws
  induction ws with
  | nil => intro rows _ i k hk; simp at hk
  | cons w ws ih =>
    intro rows h i k hk
    have h' : (rowOK FT lets flats D w (w :: ws) (hdR rows) && tabOK FT lets flats D ws (tlR rows)) = true := h
    rw [Bool.and_eq_true] at h'
    cases i with
    | zero =>
      have := rowOK_spec FT lets flats D w (w :: ws) (hdR rows) h'.1 k (by simpa using hk)
      simpa [hdR_eq] using this
    | succ i =>
      have := ih (tlR rows) h'.2 i k (by simp at hk; omega)
      rw [tlR_getD] at this
      simpa [show i + 1 + k = (i + k) + 1 by ring] using this
end Distinct67.WPF.MAA
namespace Distinct67.WPF.Raw
open Distinct67.WPF.MAA
private theorem getD_take_lt {α : Type*} (l : List α) (n k : ℕ) (d : α) (hk : k < n) :
    (l.take n).getD k d = l.getD k d := by
  induction l generalizing n k with
  | nil => simp
  | cons _ xs ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases k with
      | zero => rfl
      | succ k => exact ih n k (by omega)
theorem aa_slice : PairSlice fun a b => isJ a = false ∧ isJ b = false := by
  intro i j hij hj hab
  obtain ⟨ha, hb⟩ := hab
  by_cases hj191 : j < 191
  · have hlen : (rawW.take 191).length = 191 := by rw [List.length_take, rawW_length]; omega
    have h := tabOK_spec factT lets flats oDen (rawW.take 191) (oTab.take 191) tab_check i (j - i) (by rw [hlen]; omega)
    rw [show i + (j - i) = j by omega, getD_take_lt rawW 191 i [] (by omega),
      getD_take_lt rawW 191 j [] hj191, getD_take_lt oTab 191 i [] (by omega)] at h
    have ha' : isJb (rawW.getD i []) = false := ha
    have hb' : isJb (rawW.getD j []) = false := hb
    rw [ha', hb', Bool.false_or, Bool.false_or] at h
    exact pairOK_sound (fun m hm => factT_ok m (by omega)) oDen_ne _ _ _ h
  · have h := aaHat_fast_entry hij (by omega) hj ha
    exact pairHatOKFast_sound oDen_ne _ _ _ h
end Distinct67.WPF.Raw
end Src_Distinct67_WPF_MomAASound

namespace Distinct67.WPF.Raw

/-- All upper-triangular raw moments, with both indices in the public 227-word table. -/
theorem pair_all : PairSlice fun _ _ => True := by
  intro i j hij hj _
  cases ha : isJ (word i) <;> cases hb : isJ (word j)
  · exact aa_slice i j hij hj ⟨ha, hb⟩
  · exact aj_slice i j hij hj (by simp [ha, hb])
  · exact aj_slice i j hij hj (by simp [ha, hb])
  · exact jj_slice i j hij hj ⟨ha, hb⟩

theorem raw_pair_eq (i j : ℕ) (hij : i ≤ j) (hj : j < 227) :
    oVal i j = pairing (wkern (word i)) (wkern (word j)) :=
  pair_all i j hij hj trivial

end Distinct67.WPF.Raw
