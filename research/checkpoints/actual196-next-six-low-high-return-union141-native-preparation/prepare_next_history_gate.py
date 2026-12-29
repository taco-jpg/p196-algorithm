#!/usr/bin/env python3
"""Nine selected-history modules over148 restored accepted providers."""
from pathlib import Path, PurePosixPath
import base64, hashlib, importlib.util, io, json, os, re, resource, shutil
import signal, subprocess, sys, tarfile, time, traceback, zipfile

ROOT=Path(__file__).resolve().parents[3]
HERE=Path(__file__).resolve().parent
TEMP=Path(os.environ["RUNNER_TEMP"])
WORK=TEMP/"r95-affine-nine-consumers-work"
CONTEXT=WORK/"context"
EVIDENCE=TEMP/"r95-affine-nine-consumers-evidence"
SCOPE=HERE/"scope.json"
INTAKE=HERE/"INTAKE.json"
CLOSURE=HERE/"minimal-dependency-closure.json"
PROJECT=HERE/"PROJECT_CLOSURE.json"
SOURCE_PACKET="research/checkpoints/actual196-next-six-low-high-return-union141-native-preparation"
BRANCH="research/serotine95-affine-nine-consumers-r1-native-20261224"
WORKFLOW=".github/workflows/research-serotine95-next-history.yml"
FOUNDATION="P196.Foundations.LychrelDigitSums"
PREFIX="P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"
EXPECTED_MODULES=[
 "P196.Actual196NongrowthAdjacency.TwoEightHighThirdIncoming",
 "P196.Actual196NongrowthAdjacency.EighteenThreeNineNongrowingChain",
 "P196.Actual196NongrowthAdjacency.EighteenThreeNineHighBranchNongrowing",
 "P196.Actual196NongrowthAdjacency.TwoFiveSevenEightGrowingIncoming",
 "P196.Actual196NongrowthAdjacency.ElevenTwelveLowSecondSelection",
 "P196.Actual196NongrowthAdjacency.ElevenThreeFourteenHighThirdSelection",
 "P196.Actual196NongrowthAdjacency.TwoFiveEightZeroCutFourthProfile",
 "P196.Actual196NongrowthAdjacency.FourTenFourteenZeroCutWidth",
 "P196.Actual196NongrowthAdjacency.ThirteenSixEightSeventeenIncoming"
]
EXPECTED_ENDPOINTS=[
 "P196.Actual196NongrowthAdjacency.TwoEightHighThirdIncoming.actual196_two_eight_high_third_incoming",
 "P196.Actual196NongrowthAdjacency.EighteenThreeNineNongrowingChain.actual196_eighteen_three_nine_nongrowing_chain",
 "P196.Actual196NongrowthAdjacency.EighteenThreeNineNongrowingChain.actual196_nine_twelve_four_thirteen_high_earlier_chain",
 "P196.Actual196NongrowthAdjacency.EighteenThreeNineHighBranchNongrowing.actual196_four_ten_sixteen_high_cut_nongrowing",
 "P196.Actual196NongrowthAdjacency.EighteenThreeNineHighBranchNongrowing.actual196_eighteen_three_nine_high_branch_nongrowing",
 "P196.Actual196NongrowthAdjacency.TwoFiveSevenEightGrowingIncoming.actual196_two_five_seven_eight_growing_incoming",
 "P196.Actual196NongrowthAdjacency.ElevenTwelveLowSecondSelection.actual196_two_eighteen_third_and_upper_cut",
 "P196.Actual196NongrowthAdjacency.ElevenTwelveLowSecondSelection.actual196_five_sixteen_impossible",
 "P196.Actual196NongrowthAdjacency.ElevenTwelveLowSecondSelection.actual196_eleven_twelve_impossible",
 "P196.Actual196NongrowthAdjacency.ElevenTwelveLowSecondSelection.actual196_two_five_seven_eight_low_second_incoming",
 "P196.Actual196NongrowthAdjacency.ElevenThreeFourteenHighThirdSelection.actual196_two_fifteen_third_le_thirteen",
 "P196.Actual196NongrowthAdjacency.ElevenThreeFourteenHighThirdSelection.actual196_five_eleven_sixteen_high_cut_impossible",
 "P196.Actual196NongrowthAdjacency.ElevenThreeFourteenHighThirdSelection.actual196_eleven_three_fourteen_impossible",
 "P196.Actual196NongrowthAdjacency.ElevenThreeFourteenHighThirdSelection.actual196_two_five_seven_eight_high_third_selection",
 "P196.Actual196NongrowthAdjacency.TwoFiveEightZeroCutFourthProfile.actual196_five_eleven_twelve_fourth_ge_five",
 "P196.Actual196NongrowthAdjacency.TwoFiveEightZeroCutFourthProfile.actual196_eleven_three_five_fourth_gap",
 "P196.Actual196NongrowthAdjacency.TwoFiveEightZeroCutFourthProfile.actual196_two_five_eight_zero_cut_fourth_profile",
 "P196.Actual196NongrowthAdjacency.TwoFiveEightZeroCutFourthProfile.actual196_eighteen_three_nine_high_arm_width",
 "P196.Actual196NongrowthAdjacency.FourTenFourteenZeroCutWidth.actual196_four_ten_fourteen_zero_cut_width_ge_eight",
 "P196.Actual196NongrowthAdjacency.ThirteenSixEightSeventeenIncoming.actual196_three_six_eleven_growing_incoming",
 "P196.Actual196NongrowthAdjacency.ThirteenSixEightSeventeenIncoming.actual196_six_thirteen_three_nongrowing_incoming",
 "P196.Actual196NongrowthAdjacency.ThirteenSixEightSeventeenIncoming.actual196_thirteen_six_eight_seventeen_incoming"
]
EXPECTED_BASE_MODULES=[
 "P196.Agent104P620Witness.PrefixCertificate",
 "P196.Agent104P620Witness.PrefixInverse",
 "P196.Agent104P620Witness.LongRowsBase",
 "P196.Agent104P620Witness.FastInverse",
 "P196.Agent104P620Witness.FastRowsBase",
 "P196.Agent117P2641.Agent124FastPred",
 "P196.Direct196Overflow.ZeroGapA",
 "P196.Direct196Overflow.ZeroGapB",
 "P196.Foundations.LychrelDigitSums",
 "P196.Agent104P620Witness.ActualPrefix",
 "P196.Direct196Overflow.ZeroGapBActual",
 "P196.Direct196Overflow.ZeroGapAActual",
 "P196.Agent104P620Witness.PalindromeBridge",
 "P196.Agent104P620Witness.ShortBoundary",
 "P196.Agent104P620Witness.Agent124PrefixK",
 "P196.Direct196Overflow.ZeroGapBWhole",
 "P196.Direct196Overflow.ZeroGapAWhole",
 "P196.Direct196Overflow.ZeroGapAImageWidth",
 "P196.Agent117P2641.Agent124PrefixR",
 "P196.Agent117P2641.Agent124CodeCert",
 "P196.Agent124ForwardInvariant.A124W3Data000",
 "P196.Agent124ForwardInvariant.A124W3Data001",
 "P196.Agent124ForwardInvariant.A124W3Tree",
 "P196.Agent117P2641.Agent124LeadOne",
 "P196.Agent117P2641.Agent124PrefixL",
 "P196.Agent124ForwardInvariant.Agent124Forward",
 "P196.Agent124ForwardInvariant.A124W3Fwd000",
 "P196.Agent124ForwardInvariant.A124W3Fwd001",
 "P196.Agent124ForwardInvariant.A124W3Fwd002",
 "P196.Agent124ForwardInvariant.A124W3Fwd003",
 "P196.Agent124ForwardInvariant.A124W3Branch",
 "P196.Agent124ForwardInvariant.A124W3Final",
 "P196.Direct196Overflow.ForwardPrefix",
 "P196.Direct196Overflow.Prefix11011",
 "P196.Direct196Overflow.Prefix1011Fifth",
 "P196.Direct196Overflow.Boundary",
 "P196.Direct196Overflow.Prefix10101SixthData",
 "P196.Direct196Overflow.Prefix10101SixthRows0",
 "P196.Direct196Overflow.Prefix10101SixthRows1",
 "P196.Direct196Overflow.Prefix10101SixthRows2",
 "P196.Direct196Overflow.Prefix10101SixthRows3",
 "P196.Direct196Overflow.Prefix10101SixthShort",
 "P196.Direct196Overflow.Prefix10101Sixth",
 "P196.Direct196Overflow.Prefix1100Sixth",
 "P196.Direct196Overflow.DigitBoundary",
 "P196.Direct196Overflow.SixthBoundary",
 "P196.Direct196Overflow.Prefix101001SeventhData",
 "P196.Direct196Overflow.Prefix101001SeventhRows0",
 "P196.Direct196Overflow.Prefix101001SeventhRows1",
 "P196.Direct196Overflow.Prefix101001SeventhRows2",
 "P196.Direct196Overflow.Prefix101001SeventhRows3",
 "P196.Direct196Overflow.Prefix101001SeventhRows4",
 "P196.Direct196Overflow.Prefix101001SeventhRows5",
 "P196.Direct196Overflow.Prefix101001SeventhRows6",
 "P196.Direct196Overflow.Prefix101001SeventhRows7",
 "P196.Direct196Overflow.Prefix101001SeventhRows8",
 "P196.Direct196Overflow.Prefix101001SeventhRows9",
 "P196.Direct196Overflow.Prefix101001SeventhRows10",
 "P196.Direct196Overflow.Prefix101001SeventhRows11",
 "P196.Direct196Overflow.Prefix101001SeventhRows12",
 "P196.Direct196Overflow.Prefix101001SeventhRows13",
 "P196.Direct196Overflow.Prefix101001SeventhRows14",
 "P196.Direct196Overflow.Prefix101001SeventhRows15",
 "P196.Direct196Overflow.Prefix101001SeventhShortBase",
 "P196.Direct196Overflow.Prefix101001SeventhShortSlices0",
 "P196.Direct196Overflow.Prefix101001SeventhShortSlices1",
 "P196.Direct196Overflow.Prefix101001SeventhShortSlices2",
 "P196.Direct196Overflow.Prefix101001SeventhShortSlices3",
 "P196.Direct196Overflow.Prefix101001SeventhShortSlices4",
 "P196.Direct196Overflow.Prefix101001SeventhShortSlices5",
 "P196.Direct196Overflow.Prefix101001SeventhShortSlices6",
 "P196.Direct196Overflow.Prefix101001SeventhShortSlices7",
 "P196.Direct196Overflow.Prefix101001SeventhShortSlices8",
 "P196.Direct196Overflow.Prefix101001SeventhShortSlices9",
 "P196.Direct196Overflow.Prefix101001SeventhShort",
 "P196.Direct196Overflow.Prefix101001Seventh",
 "P196.Direct196Overflow.SeventhBoundary",
 "P196.Direct196Overflow.ZeroGapCoverage",
 "P196.Direct196Overflow.ZeroGap196",
 "P196.Direct196Overflow.ZeroGapBImageWidth",
 "P196.Direct196Overflow.ZeroGap196Strong",
 "P196.Direct196Overflow.ZeroGapASecond",
 "P196.Direct196Overflow.ZeroGapASecondActual",
 "P196.Direct196Nongrowth.FiveSmallIncoming",
 "P196.Direct196Nongrowth.TwoTenTwelveIncoming",
 "P196.Actual196NongrowthAdjacency.GrowingNineUpperCutBoundary",
 "P196.Actual196NongrowthAdjacency.OuterOneThreeColumnImage",
 "P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal",
 "P196.Actual196NongrowthAdjacency.ReturnedNineFourteenIncomingProfile",
 "P196.Actual196NongrowthAdjacency.NineFourteenTenTwoIncomingProfile",
 "P196.Actual196NongrowthAdjacency.OneNineTwelveIncomingProfile"
]
EXPECTED_EXTRA_MODULES=[
 "P196.Actual196NongrowthAdjacency.TenEightFourObstruction",
 "P196.Actual196NongrowthAdjacency.TenSeventeenThirteenObstruction",
 "P196.Actual196NongrowthAdjacency.OneNineTwelveOffDiagonalIncomingProfile"
]
EXPECTED_PREVIOUS_MODULES=EXPECTED_BASE_MODULES+EXPECTED_EXTRA_MODULES
EXPECTED_EXISTING_FOUR_MODULES=["P196.Actual196NongrowthAdjacency.TwelveSevenNineAffineIncomingProfile","P196.Actual196NongrowthAdjacency.FiveNineSmallIncomingProfile","P196.Actual196NongrowthAdjacency.FiveNineUpperSmallIncomingProfile","P196.Actual196NongrowthAdjacency.SixteenNineSmallFivePredecessorProfile"]
EXPECTED_RECEIVED_SIX_MODULES=["P196.Actual196NongrowthAdjacency.SixThreeNineIncomingProfile","P196.Actual196NongrowthAdjacency.SixThreeFourteenFourPredecessorProfile","P196.Actual196NongrowthAdjacency.FiveNineNineIncomingProfile","P196.Actual196NongrowthAdjacency.ThreeFourFourIncomingObstruction","P196.Actual196NongrowthAdjacency.ThreeTenFourteenAffineIncomingProfile","P196.Actual196NongrowthAdjacency.ThreeTenFourteenSelectedIncomingProfile"]
EXPECTED_RECEIVED_CASES=["run-51978201218","run-51965385590","run-52119975011"]
EXPECTED_INTERMEDIATE_MODULES=EXPECTED_PREVIOUS_MODULES+EXPECTED_EXISTING_FOUR_MODULES
EXPECTED_BASE104_MODULES=["P196.Agent104P620Witness.PrefixCertificate","P196.Agent104P620Witness.PrefixInverse","P196.Agent104P620Witness.LongRowsBase","P196.Agent104P620Witness.FastInverse","P196.Agent104P620Witness.FastRowsBase","P196.Agent117P2641.Agent124FastPred","P196.Direct196Overflow.ZeroGapA","P196.Direct196Overflow.ZeroGapB","P196.Foundations.LychrelDigitSums","P196.Agent104P620Witness.ActualPrefix","P196.Direct196Overflow.ZeroGapBActual","P196.Direct196Overflow.ZeroGapAActual","P196.Agent104P620Witness.PalindromeBridge","P196.Agent104P620Witness.ShortBoundary","P196.Agent104P620Witness.Agent124PrefixK","P196.Direct196Overflow.ZeroGapBWhole","P196.Direct196Overflow.ZeroGapAWhole","P196.Direct196Overflow.ZeroGapAImageWidth","P196.Agent117P2641.Agent124PrefixR","P196.Agent117P2641.Agent124CodeCert","P196.Agent124ForwardInvariant.A124W3Data000","P196.Agent124ForwardInvariant.A124W3Data001","P196.Agent124ForwardInvariant.A124W3Tree","P196.Agent117P2641.Agent124LeadOne","P196.Agent117P2641.Agent124PrefixL","P196.Agent124ForwardInvariant.Agent124Forward","P196.Agent124ForwardInvariant.A124W3Fwd000","P196.Agent124ForwardInvariant.A124W3Fwd001","P196.Agent124ForwardInvariant.A124W3Fwd002","P196.Agent124ForwardInvariant.A124W3Fwd003","P196.Agent124ForwardInvariant.A124W3Branch","P196.Agent124ForwardInvariant.A124W3Final","P196.Direct196Overflow.ForwardPrefix","P196.Direct196Overflow.Prefix11011","P196.Direct196Overflow.Prefix1011Fifth","P196.Direct196Overflow.Boundary","P196.Direct196Overflow.Prefix10101SixthData","P196.Direct196Overflow.Prefix10101SixthRows0","P196.Direct196Overflow.Prefix10101SixthRows1","P196.Direct196Overflow.Prefix10101SixthRows2","P196.Direct196Overflow.Prefix10101SixthRows3","P196.Direct196Overflow.Prefix10101SixthShort","P196.Direct196Overflow.Prefix10101Sixth","P196.Direct196Overflow.Prefix1100Sixth","P196.Direct196Overflow.DigitBoundary","P196.Direct196Overflow.SixthBoundary","P196.Direct196Overflow.Prefix101001SeventhData","P196.Direct196Overflow.Prefix101001SeventhRows0","P196.Direct196Overflow.Prefix101001SeventhRows1","P196.Direct196Overflow.Prefix101001SeventhRows2","P196.Direct196Overflow.Prefix101001SeventhRows3","P196.Direct196Overflow.Prefix101001SeventhRows4","P196.Direct196Overflow.Prefix101001SeventhRows5","P196.Direct196Overflow.Prefix101001SeventhRows6","P196.Direct196Overflow.Prefix101001SeventhRows7","P196.Direct196Overflow.Prefix101001SeventhRows8","P196.Direct196Overflow.Prefix101001SeventhRows9","P196.Direct196Overflow.Prefix101001SeventhRows10","P196.Direct196Overflow.Prefix101001SeventhRows11","P196.Direct196Overflow.Prefix101001SeventhRows12","P196.Direct196Overflow.Prefix101001SeventhRows13","P196.Direct196Overflow.Prefix101001SeventhRows14","P196.Direct196Overflow.Prefix101001SeventhRows15","P196.Direct196Overflow.Prefix101001SeventhShortBase","P196.Direct196Overflow.Prefix101001SeventhShortSlices0","P196.Direct196Overflow.Prefix101001SeventhShortSlices1","P196.Direct196Overflow.Prefix101001SeventhShortSlices2","P196.Direct196Overflow.Prefix101001SeventhShortSlices3","P196.Direct196Overflow.Prefix101001SeventhShortSlices4","P196.Direct196Overflow.Prefix101001SeventhShortSlices5","P196.Direct196Overflow.Prefix101001SeventhShortSlices6","P196.Direct196Overflow.Prefix101001SeventhShortSlices7","P196.Direct196Overflow.Prefix101001SeventhShortSlices8","P196.Direct196Overflow.Prefix101001SeventhShortSlices9","P196.Direct196Overflow.Prefix101001SeventhShort","P196.Direct196Overflow.Prefix101001Seventh","P196.Direct196Overflow.SeventhBoundary","P196.Direct196Overflow.ZeroGapCoverage","P196.Direct196Overflow.ZeroGap196","P196.Direct196Overflow.ZeroGapBImageWidth","P196.Direct196Overflow.ZeroGap196Strong","P196.Direct196Overflow.ZeroGapASecond","P196.Direct196Overflow.ZeroGapASecondActual","P196.Direct196Nongrowth.FiveSmallIncoming","P196.Direct196Nongrowth.TwoTenTwelveIncoming","P196.Actual196NongrowthAdjacency.GrowingNineUpperCutBoundary","P196.Actual196NongrowthAdjacency.OuterOneThreeColumnImage","P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal","P196.Actual196NongrowthAdjacency.ReturnedNineFourteenIncomingProfile","P196.Actual196NongrowthAdjacency.NineFourteenTenTwoIncomingProfile","P196.Actual196NongrowthAdjacency.OneNineTwelveIncomingProfile","P196.Actual196NongrowthAdjacency.TenEightFourObstruction","P196.Actual196NongrowthAdjacency.TenSeventeenThirteenObstruction","P196.Actual196NongrowthAdjacency.OneNineTwelveOffDiagonalIncomingProfile","P196.Actual196NongrowthAdjacency.TwelveSevenNineAffineIncomingProfile","P196.Actual196NongrowthAdjacency.ThreeTenFourteenAffineIncomingProfile","P196.Actual196NongrowthAdjacency.ThreeTenFourteenSelectedIncomingProfile","P196.Actual196NongrowthAdjacency.SixThreeNineIncomingProfile","P196.Actual196NongrowthAdjacency.SixThreeFourteenFourPredecessorProfile","P196.Actual196NongrowthAdjacency.ThreeFourFourIncomingObstruction","P196.Actual196NongrowthAdjacency.FiveNineSmallIncomingProfile","P196.Actual196NongrowthAdjacency.FiveNineUpperSmallIncomingProfile","P196.Actual196NongrowthAdjacency.FiveNineNineIncomingProfile","P196.Actual196NongrowthAdjacency.SixteenNineSmallFivePredecessorProfile"]
EXPECTED_HISTORY6_MODULES=["P196.Actual196NongrowthAdjacency.ThreeTenFourteenAcceptedContinuations","P196.Actual196NongrowthAdjacency.ThreeTenFourteenClockCompleteContinuations","P196.Actual196NongrowthAdjacency.ThreeTenFourteenFiveNineContinuations","P196.Actual196NongrowthAdjacency.SixteenNineSmallClockCompleteProfile","P196.Actual196NongrowthAdjacency.TenEightThirteenIncomingProfile","P196.Actual196NongrowthAdjacency.EighteenEighteenFourWidthFiveObstruction"]
EXPECTED_HISTORY_CASES=["run-52155028193","run-52148455639"]
EXPECTED_UNION110_MODULES=["P196.Agent104P620Witness.PrefixCertificate","P196.Agent104P620Witness.PrefixInverse","P196.Agent104P620Witness.LongRowsBase","P196.Agent104P620Witness.FastInverse","P196.Agent104P620Witness.FastRowsBase","P196.Agent117P2641.Agent124FastPred","P196.Direct196Overflow.ZeroGapA","P196.Direct196Overflow.ZeroGapB","P196.Foundations.LychrelDigitSums","P196.Agent104P620Witness.ActualPrefix","P196.Direct196Overflow.ZeroGapBActual","P196.Direct196Overflow.ZeroGapAActual","P196.Agent104P620Witness.PalindromeBridge","P196.Agent104P620Witness.ShortBoundary","P196.Agent104P620Witness.Agent124PrefixK","P196.Direct196Overflow.ZeroGapBWhole","P196.Direct196Overflow.ZeroGapAWhole","P196.Direct196Overflow.ZeroGapAImageWidth","P196.Agent117P2641.Agent124PrefixR","P196.Agent117P2641.Agent124CodeCert","P196.Agent124ForwardInvariant.A124W3Data000","P196.Agent124ForwardInvariant.A124W3Data001","P196.Agent124ForwardInvariant.A124W3Tree","P196.Agent117P2641.Agent124LeadOne","P196.Agent117P2641.Agent124PrefixL","P196.Agent124ForwardInvariant.Agent124Forward","P196.Agent124ForwardInvariant.A124W3Fwd000","P196.Agent124ForwardInvariant.A124W3Fwd001","P196.Agent124ForwardInvariant.A124W3Fwd002","P196.Agent124ForwardInvariant.A124W3Fwd003","P196.Agent124ForwardInvariant.A124W3Branch","P196.Agent124ForwardInvariant.A124W3Final","P196.Direct196Overflow.ForwardPrefix","P196.Direct196Overflow.Prefix11011","P196.Direct196Overflow.Prefix1011Fifth","P196.Direct196Overflow.Boundary","P196.Direct196Overflow.Prefix10101SixthData","P196.Direct196Overflow.Prefix10101SixthRows0","P196.Direct196Overflow.Prefix10101SixthRows1","P196.Direct196Overflow.Prefix10101SixthRows2","P196.Direct196Overflow.Prefix10101SixthRows3","P196.Direct196Overflow.Prefix10101SixthShort","P196.Direct196Overflow.Prefix10101Sixth","P196.Direct196Overflow.Prefix1100Sixth","P196.Direct196Overflow.DigitBoundary","P196.Direct196Overflow.SixthBoundary","P196.Direct196Overflow.Prefix101001SeventhData","P196.Direct196Overflow.Prefix101001SeventhRows0","P196.Direct196Overflow.Prefix101001SeventhRows1","P196.Direct196Overflow.Prefix101001SeventhRows2","P196.Direct196Overflow.Prefix101001SeventhRows3","P196.Direct196Overflow.Prefix101001SeventhRows4","P196.Direct196Overflow.Prefix101001SeventhRows5","P196.Direct196Overflow.Prefix101001SeventhRows6","P196.Direct196Overflow.Prefix101001SeventhRows7","P196.Direct196Overflow.Prefix101001SeventhRows8","P196.Direct196Overflow.Prefix101001SeventhRows9","P196.Direct196Overflow.Prefix101001SeventhRows10","P196.Direct196Overflow.Prefix101001SeventhRows11","P196.Direct196Overflow.Prefix101001SeventhRows12","P196.Direct196Overflow.Prefix101001SeventhRows13","P196.Direct196Overflow.Prefix101001SeventhRows14","P196.Direct196Overflow.Prefix101001SeventhRows15","P196.Direct196Overflow.Prefix101001SeventhShortBase","P196.Direct196Overflow.Prefix101001SeventhShortSlices0","P196.Direct196Overflow.Prefix101001SeventhShortSlices1","P196.Direct196Overflow.Prefix101001SeventhShortSlices2","P196.Direct196Overflow.Prefix101001SeventhShortSlices3","P196.Direct196Overflow.Prefix101001SeventhShortSlices4","P196.Direct196Overflow.Prefix101001SeventhShortSlices5","P196.Direct196Overflow.Prefix101001SeventhShortSlices6","P196.Direct196Overflow.Prefix101001SeventhShortSlices7","P196.Direct196Overflow.Prefix101001SeventhShortSlices8","P196.Direct196Overflow.Prefix101001SeventhShortSlices9","P196.Direct196Overflow.Prefix101001SeventhShort","P196.Direct196Overflow.Prefix101001Seventh","P196.Direct196Overflow.SeventhBoundary","P196.Direct196Overflow.ZeroGapCoverage","P196.Direct196Overflow.ZeroGap196","P196.Direct196Overflow.ZeroGapBImageWidth","P196.Direct196Overflow.ZeroGap196Strong","P196.Direct196Overflow.ZeroGapASecond","P196.Direct196Overflow.ZeroGapASecondActual","P196.Direct196Nongrowth.FiveSmallIncoming","P196.Direct196Nongrowth.TwoTenTwelveIncoming","P196.Actual196NongrowthAdjacency.GrowingNineUpperCutBoundary","P196.Actual196NongrowthAdjacency.OuterOneThreeColumnImage","P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal","P196.Actual196NongrowthAdjacency.ReturnedNineFourteenIncomingProfile","P196.Actual196NongrowthAdjacency.NineFourteenTenTwoIncomingProfile","P196.Actual196NongrowthAdjacency.OneNineTwelveIncomingProfile","P196.Actual196NongrowthAdjacency.TenEightFourObstruction","P196.Actual196NongrowthAdjacency.TenSeventeenThirteenObstruction","P196.Actual196NongrowthAdjacency.OneNineTwelveOffDiagonalIncomingProfile","P196.Actual196NongrowthAdjacency.TwelveSevenNineAffineIncomingProfile","P196.Actual196NongrowthAdjacency.ThreeTenFourteenAffineIncomingProfile","P196.Actual196NongrowthAdjacency.ThreeTenFourteenSelectedIncomingProfile","P196.Actual196NongrowthAdjacency.SixThreeNineIncomingProfile","P196.Actual196NongrowthAdjacency.SixThreeFourteenFourPredecessorProfile","P196.Actual196NongrowthAdjacency.ThreeFourFourIncomingObstruction","P196.Actual196NongrowthAdjacency.FiveNineSmallIncomingProfile","P196.Actual196NongrowthAdjacency.FiveNineUpperSmallIncomingProfile","P196.Actual196NongrowthAdjacency.FiveNineNineIncomingProfile","P196.Actual196NongrowthAdjacency.SixteenNineSmallFivePredecessorProfile","P196.Actual196NongrowthAdjacency.ThreeTenFourteenAcceptedContinuations","P196.Actual196NongrowthAdjacency.ThreeTenFourteenClockCompleteContinuations","P196.Actual196NongrowthAdjacency.ThreeTenFourteenFiveNineContinuations","P196.Actual196NongrowthAdjacency.SixteenNineSmallClockCompleteProfile","P196.Actual196NongrowthAdjacency.TenEightThirteenIncomingProfile","P196.Actual196NongrowthAdjacency.EighteenEighteenFourWidthFiveObstruction"]
EXPECTED_RECEIVED174_MODULES=["P196.Actual196NongrowthAdjacency.TenSeventeenFourIncomingProfile"]
EXPECTED_UNION111_MODULES=["P196.Agent104P620Witness.PrefixCertificate","P196.Agent104P620Witness.PrefixInverse","P196.Agent104P620Witness.LongRowsBase","P196.Agent104P620Witness.FastInverse","P196.Agent104P620Witness.FastRowsBase","P196.Agent117P2641.Agent124FastPred","P196.Direct196Overflow.ZeroGapA","P196.Direct196Overflow.ZeroGapB","P196.Foundations.LychrelDigitSums","P196.Agent104P620Witness.ActualPrefix","P196.Direct196Overflow.ZeroGapBActual","P196.Direct196Overflow.ZeroGapAActual","P196.Agent104P620Witness.PalindromeBridge","P196.Agent104P620Witness.ShortBoundary","P196.Agent104P620Witness.Agent124PrefixK","P196.Direct196Overflow.ZeroGapBWhole","P196.Direct196Overflow.ZeroGapAWhole","P196.Direct196Overflow.ZeroGapAImageWidth","P196.Agent117P2641.Agent124PrefixR","P196.Agent117P2641.Agent124CodeCert","P196.Agent124ForwardInvariant.A124W3Data000","P196.Agent124ForwardInvariant.A124W3Data001","P196.Agent124ForwardInvariant.A124W3Tree","P196.Agent117P2641.Agent124LeadOne","P196.Agent117P2641.Agent124PrefixL","P196.Agent124ForwardInvariant.Agent124Forward","P196.Agent124ForwardInvariant.A124W3Fwd000","P196.Agent124ForwardInvariant.A124W3Fwd001","P196.Agent124ForwardInvariant.A124W3Fwd002","P196.Agent124ForwardInvariant.A124W3Fwd003","P196.Agent124ForwardInvariant.A124W3Branch","P196.Agent124ForwardInvariant.A124W3Final","P196.Direct196Overflow.ForwardPrefix","P196.Direct196Overflow.Prefix11011","P196.Direct196Overflow.Prefix1011Fifth","P196.Direct196Overflow.Boundary","P196.Direct196Overflow.Prefix10101SixthData","P196.Direct196Overflow.Prefix10101SixthRows0","P196.Direct196Overflow.Prefix10101SixthRows1","P196.Direct196Overflow.Prefix10101SixthRows2","P196.Direct196Overflow.Prefix10101SixthRows3","P196.Direct196Overflow.Prefix10101SixthShort","P196.Direct196Overflow.Prefix10101Sixth","P196.Direct196Overflow.Prefix1100Sixth","P196.Direct196Overflow.DigitBoundary","P196.Direct196Overflow.SixthBoundary","P196.Direct196Overflow.Prefix101001SeventhData","P196.Direct196Overflow.Prefix101001SeventhRows0","P196.Direct196Overflow.Prefix101001SeventhRows1","P196.Direct196Overflow.Prefix101001SeventhRows2","P196.Direct196Overflow.Prefix101001SeventhRows3","P196.Direct196Overflow.Prefix101001SeventhRows4","P196.Direct196Overflow.Prefix101001SeventhRows5","P196.Direct196Overflow.Prefix101001SeventhRows6","P196.Direct196Overflow.Prefix101001SeventhRows7","P196.Direct196Overflow.Prefix101001SeventhRows8","P196.Direct196Overflow.Prefix101001SeventhRows9","P196.Direct196Overflow.Prefix101001SeventhRows10","P196.Direct196Overflow.Prefix101001SeventhRows11","P196.Direct196Overflow.Prefix101001SeventhRows12","P196.Direct196Overflow.Prefix101001SeventhRows13","P196.Direct196Overflow.Prefix101001SeventhRows14","P196.Direct196Overflow.Prefix101001SeventhRows15","P196.Direct196Overflow.Prefix101001SeventhShortBase","P196.Direct196Overflow.Prefix101001SeventhShortSlices0","P196.Direct196Overflow.Prefix101001SeventhShortSlices1","P196.Direct196Overflow.Prefix101001SeventhShortSlices2","P196.Direct196Overflow.Prefix101001SeventhShortSlices3","P196.Direct196Overflow.Prefix101001SeventhShortSlices4","P196.Direct196Overflow.Prefix101001SeventhShortSlices5","P196.Direct196Overflow.Prefix101001SeventhShortSlices6","P196.Direct196Overflow.Prefix101001SeventhShortSlices7","P196.Direct196Overflow.Prefix101001SeventhShortSlices8","P196.Direct196Overflow.Prefix101001SeventhShortSlices9","P196.Direct196Overflow.Prefix101001SeventhShort","P196.Direct196Overflow.Prefix101001Seventh","P196.Direct196Overflow.SeventhBoundary","P196.Direct196Overflow.ZeroGapCoverage","P196.Direct196Overflow.ZeroGap196","P196.Direct196Overflow.ZeroGapBImageWidth","P196.Direct196Overflow.ZeroGap196Strong","P196.Direct196Overflow.ZeroGapASecond","P196.Direct196Overflow.ZeroGapASecondActual","P196.Direct196Nongrowth.FiveSmallIncoming","P196.Direct196Nongrowth.TwoTenTwelveIncoming","P196.Actual196NongrowthAdjacency.GrowingNineUpperCutBoundary","P196.Actual196NongrowthAdjacency.OuterOneThreeColumnImage","P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal","P196.Actual196NongrowthAdjacency.ReturnedNineFourteenIncomingProfile","P196.Actual196NongrowthAdjacency.NineFourteenTenTwoIncomingProfile","P196.Actual196NongrowthAdjacency.OneNineTwelveIncomingProfile","P196.Actual196NongrowthAdjacency.TenEightFourObstruction","P196.Actual196NongrowthAdjacency.TenSeventeenThirteenObstruction","P196.Actual196NongrowthAdjacency.OneNineTwelveOffDiagonalIncomingProfile","P196.Actual196NongrowthAdjacency.TwelveSevenNineAffineIncomingProfile","P196.Actual196NongrowthAdjacency.ThreeTenFourteenAffineIncomingProfile","P196.Actual196NongrowthAdjacency.ThreeTenFourteenSelectedIncomingProfile","P196.Actual196NongrowthAdjacency.SixThreeNineIncomingProfile","P196.Actual196NongrowthAdjacency.SixThreeFourteenFourPredecessorProfile","P196.Actual196NongrowthAdjacency.ThreeFourFourIncomingObstruction","P196.Actual196NongrowthAdjacency.FiveNineSmallIncomingProfile","P196.Actual196NongrowthAdjacency.FiveNineUpperSmallIncomingProfile","P196.Actual196NongrowthAdjacency.FiveNineNineIncomingProfile","P196.Actual196NongrowthAdjacency.SixteenNineSmallFivePredecessorProfile","P196.Actual196NongrowthAdjacency.ThreeTenFourteenAcceptedContinuations","P196.Actual196NongrowthAdjacency.ThreeTenFourteenClockCompleteContinuations","P196.Actual196NongrowthAdjacency.ThreeTenFourteenFiveNineContinuations","P196.Actual196NongrowthAdjacency.SixteenNineSmallClockCompleteProfile","P196.Actual196NongrowthAdjacency.TenEightThirteenIncomingProfile","P196.Actual196NongrowthAdjacency.EighteenEighteenFourWidthFiveObstruction","P196.Actual196NongrowthAdjacency.TenSeventeenFourIncomingProfile"]
EXPECTED_HISTORY3_MODULES=["P196.Actual196NongrowthAdjacency.TenNineOneIncomingProfile","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction","P196.Prefix10171.Branch1279.PhysicalTransport"]
EXPECTED_UNION114_MODULES=[
 "P196.Agent104P620Witness.PrefixCertificate",
 "P196.Agent104P620Witness.PrefixInverse",
 "P196.Agent104P620Witness.LongRowsBase",
 "P196.Agent104P620Witness.FastInverse",
 "P196.Agent104P620Witness.FastRowsBase",
 "P196.Agent117P2641.Agent124FastPred",
 "P196.Direct196Overflow.ZeroGapA",
 "P196.Direct196Overflow.ZeroGapB",
 "P196.Foundations.LychrelDigitSums",
 "P196.Agent104P620Witness.ActualPrefix",
 "P196.Direct196Overflow.ZeroGapBActual",
 "P196.Direct196Overflow.ZeroGapAActual",
 "P196.Agent104P620Witness.PalindromeBridge",
 "P196.Agent104P620Witness.ShortBoundary",
 "P196.Agent104P620Witness.Agent124PrefixK",
 "P196.Direct196Overflow.ZeroGapBWhole",
 "P196.Direct196Overflow.ZeroGapAWhole",
 "P196.Direct196Overflow.ZeroGapAImageWidth",
 "P196.Agent117P2641.Agent124PrefixR",
 "P196.Agent117P2641.Agent124CodeCert",
 "P196.Agent124ForwardInvariant.A124W3Data000",
 "P196.Agent124ForwardInvariant.A124W3Data001",
 "P196.Agent124ForwardInvariant.A124W3Tree",
 "P196.Agent117P2641.Agent124LeadOne",
 "P196.Agent117P2641.Agent124PrefixL",
 "P196.Agent124ForwardInvariant.Agent124Forward",
 "P196.Agent124ForwardInvariant.A124W3Fwd000",
 "P196.Agent124ForwardInvariant.A124W3Fwd001",
 "P196.Agent124ForwardInvariant.A124W3Fwd002",
 "P196.Agent124ForwardInvariant.A124W3Fwd003",
 "P196.Agent124ForwardInvariant.A124W3Branch",
 "P196.Agent124ForwardInvariant.A124W3Final",
 "P196.Direct196Overflow.ForwardPrefix",
 "P196.Direct196Overflow.Prefix11011",
 "P196.Direct196Overflow.Prefix1011Fifth",
 "P196.Direct196Overflow.Boundary",
 "P196.Direct196Overflow.Prefix10101SixthData",
 "P196.Direct196Overflow.Prefix10101SixthRows0",
 "P196.Direct196Overflow.Prefix10101SixthRows1",
 "P196.Direct196Overflow.Prefix10101SixthRows2",
 "P196.Direct196Overflow.Prefix10101SixthRows3",
 "P196.Direct196Overflow.Prefix10101SixthShort",
 "P196.Direct196Overflow.Prefix10101Sixth",
 "P196.Direct196Overflow.Prefix1100Sixth",
 "P196.Direct196Overflow.DigitBoundary",
 "P196.Direct196Overflow.SixthBoundary",
 "P196.Direct196Overflow.Prefix101001SeventhData",
 "P196.Direct196Overflow.Prefix101001SeventhRows0",
 "P196.Direct196Overflow.Prefix101001SeventhRows1",
 "P196.Direct196Overflow.Prefix101001SeventhRows2",
 "P196.Direct196Overflow.Prefix101001SeventhRows3",
 "P196.Direct196Overflow.Prefix101001SeventhRows4",
 "P196.Direct196Overflow.Prefix101001SeventhRows5",
 "P196.Direct196Overflow.Prefix101001SeventhRows6",
 "P196.Direct196Overflow.Prefix101001SeventhRows7",
 "P196.Direct196Overflow.Prefix101001SeventhRows8",
 "P196.Direct196Overflow.Prefix101001SeventhRows9",
 "P196.Direct196Overflow.Prefix101001SeventhRows10",
 "P196.Direct196Overflow.Prefix101001SeventhRows11",
 "P196.Direct196Overflow.Prefix101001SeventhRows12",
 "P196.Direct196Overflow.Prefix101001SeventhRows13",
 "P196.Direct196Overflow.Prefix101001SeventhRows14",
 "P196.Direct196Overflow.Prefix101001SeventhRows15",
 "P196.Direct196Overflow.Prefix101001SeventhShortBase",
 "P196.Direct196Overflow.Prefix101001SeventhShortSlices0",
 "P196.Direct196Overflow.Prefix101001SeventhShortSlices1",
 "P196.Direct196Overflow.Prefix101001SeventhShortSlices2",
 "P196.Direct196Overflow.Prefix101001SeventhShortSlices3",
 "P196.Direct196Overflow.Prefix101001SeventhShortSlices4",
 "P196.Direct196Overflow.Prefix101001SeventhShortSlices5",
 "P196.Direct196Overflow.Prefix101001SeventhShortSlices6",
 "P196.Direct196Overflow.Prefix101001SeventhShortSlices7",
 "P196.Direct196Overflow.Prefix101001SeventhShortSlices8",
 "P196.Direct196Overflow.Prefix101001SeventhShortSlices9",
 "P196.Direct196Overflow.Prefix101001SeventhShort",
 "P196.Direct196Overflow.Prefix101001Seventh",
 "P196.Direct196Overflow.SeventhBoundary",
 "P196.Direct196Overflow.ZeroGapCoverage",
 "P196.Direct196Overflow.ZeroGap196",
 "P196.Direct196Overflow.ZeroGapBImageWidth",
 "P196.Direct196Overflow.ZeroGap196Strong",
 "P196.Direct196Overflow.ZeroGapASecond",
 "P196.Direct196Overflow.ZeroGapASecondActual",
 "P196.Direct196Nongrowth.FiveSmallIncoming",
 "P196.Direct196Nongrowth.TwoTenTwelveIncoming",
 "P196.Actual196NongrowthAdjacency.GrowingNineUpperCutBoundary",
 "P196.Actual196NongrowthAdjacency.OuterOneThreeColumnImage",
 "P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal",
 "P196.Actual196NongrowthAdjacency.ReturnedNineFourteenIncomingProfile",
 "P196.Actual196NongrowthAdjacency.NineFourteenTenTwoIncomingProfile",
 "P196.Actual196NongrowthAdjacency.OneNineTwelveIncomingProfile",
 "P196.Actual196NongrowthAdjacency.TenEightFourObstruction",
 "P196.Actual196NongrowthAdjacency.TenSeventeenThirteenObstruction",
 "P196.Actual196NongrowthAdjacency.OneNineTwelveOffDiagonalIncomingProfile",
 "P196.Actual196NongrowthAdjacency.TwelveSevenNineAffineIncomingProfile",
 "P196.Actual196NongrowthAdjacency.ThreeTenFourteenAffineIncomingProfile",
 "P196.Actual196NongrowthAdjacency.ThreeTenFourteenSelectedIncomingProfile",
 "P196.Actual196NongrowthAdjacency.SixThreeNineIncomingProfile",
 "P196.Actual196NongrowthAdjacency.SixThreeFourteenFourPredecessorProfile",
 "P196.Actual196NongrowthAdjacency.ThreeFourFourIncomingObstruction",
 "P196.Actual196NongrowthAdjacency.FiveNineSmallIncomingProfile",
 "P196.Actual196NongrowthAdjacency.FiveNineUpperSmallIncomingProfile",
 "P196.Actual196NongrowthAdjacency.FiveNineNineIncomingProfile",
 "P196.Actual196NongrowthAdjacency.SixteenNineSmallFivePredecessorProfile",
 "P196.Actual196NongrowthAdjacency.ThreeTenFourteenAcceptedContinuations",
 "P196.Actual196NongrowthAdjacency.ThreeTenFourteenClockCompleteContinuations",
 "P196.Actual196NongrowthAdjacency.ThreeTenFourteenFiveNineContinuations",
 "P196.Actual196NongrowthAdjacency.SixteenNineSmallClockCompleteProfile",
 "P196.Actual196NongrowthAdjacency.TenEightThirteenIncomingProfile",
 "P196.Actual196NongrowthAdjacency.EighteenEighteenFourWidthFiveObstruction",
 "P196.Actual196NongrowthAdjacency.TenSeventeenFourIncomingProfile",
 "P196.Actual196NongrowthAdjacency.TenNineOneIncomingProfile",
 "P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction",
 "P196.Prefix10171.Branch1279.PhysicalTransport"
]
EXPECTED_NATIVE8_THREE_MODULES=[
 "P196.Actual196NongrowthAdjacency.ThreeTenFourteenFiveNineGrowthRefinement",
 "P196.Actual196NongrowthAdjacency.ThreeTenFourteenGrowingBitZeroFourthProfile",
 "P196.Actual196NongrowthAdjacency.ThreeTenFourteenFiveNineNongrowingSelection"
]
EXPECTED_NATIVE8_CASES=[
 "run-52170111601"
]
EXPECTED_UNION117_MODULES=[
 "P196.Agent104P620Witness.PrefixCertificate",
 "P196.Agent104P620Witness.PrefixInverse",
 "P196.Agent104P620Witness.LongRowsBase",
 "P196.Agent104P620Witness.FastInverse",
 "P196.Agent104P620Witness.FastRowsBase",
 "P196.Agent117P2641.Agent124FastPred",
 "P196.Direct196Overflow.ZeroGapA",
 "P196.Direct196Overflow.ZeroGapB",
 "P196.Foundations.LychrelDigitSums",
 "P196.Agent104P620Witness.ActualPrefix",
 "P196.Direct196Overflow.ZeroGapBActual",
 "P196.Direct196Overflow.ZeroGapAActual",
 "P196.Agent104P620Witness.PalindromeBridge",
 "P196.Agent104P620Witness.ShortBoundary",
 "P196.Agent104P620Witness.Agent124PrefixK",
 "P196.Direct196Overflow.ZeroGapBWhole",
 "P196.Direct196Overflow.ZeroGapAWhole",
 "P196.Direct196Overflow.ZeroGapAImageWidth",
 "P196.Agent117P2641.Agent124PrefixR",
 "P196.Agent117P2641.Agent124CodeCert",
 "P196.Agent124ForwardInvariant.A124W3Data000",
 "P196.Agent124ForwardInvariant.A124W3Data001",
 "P196.Agent124ForwardInvariant.A124W3Tree",
 "P196.Agent117P2641.Agent124LeadOne",
 "P196.Agent117P2641.Agent124PrefixL",
 "P196.Agent124ForwardInvariant.Agent124Forward",
 "P196.Agent124ForwardInvariant.A124W3Fwd000",
 "P196.Agent124ForwardInvariant.A124W3Fwd001",
 "P196.Agent124ForwardInvariant.A124W3Fwd002",
 "P196.Agent124ForwardInvariant.A124W3Fwd003",
 "P196.Agent124ForwardInvariant.A124W3Branch",
 "P196.Agent124ForwardInvariant.A124W3Final",
 "P196.Direct196Overflow.ForwardPrefix",
 "P196.Direct196Overflow.Prefix11011",
 "P196.Direct196Overflow.Prefix1011Fifth",
 "P196.Direct196Overflow.Boundary",
 "P196.Direct196Overflow.Prefix10101SixthData",
 "P196.Direct196Overflow.Prefix10101SixthRows0",
 "P196.Direct196Overflow.Prefix10101SixthRows1",
 "P196.Direct196Overflow.Prefix10101SixthRows2",
 "P196.Direct196Overflow.Prefix10101SixthRows3",
 "P196.Direct196Overflow.Prefix10101SixthShort",
 "P196.Direct196Overflow.Prefix10101Sixth",
 "P196.Direct196Overflow.Prefix1100Sixth",
 "P196.Direct196Overflow.DigitBoundary",
 "P196.Direct196Overflow.SixthBoundary",
 "P196.Direct196Overflow.Prefix101001SeventhData",
 "P196.Direct196Overflow.Prefix101001SeventhRows0",
 "P196.Direct196Overflow.Prefix101001SeventhRows1",
 "P196.Direct196Overflow.Prefix101001SeventhRows2",
 "P196.Direct196Overflow.Prefix101001SeventhRows3",
 "P196.Direct196Overflow.Prefix101001SeventhRows4",
 "P196.Direct196Overflow.Prefix101001SeventhRows5",
 "P196.Direct196Overflow.Prefix101001SeventhRows6",
 "P196.Direct196Overflow.Prefix101001SeventhRows7",
 "P196.Direct196Overflow.Prefix101001SeventhRows8",
 "P196.Direct196Overflow.Prefix101001SeventhRows9",
 "P196.Direct196Overflow.Prefix101001SeventhRows10",
 "P196.Direct196Overflow.Prefix101001SeventhRows11",
 "P196.Direct196Overflow.Prefix101001SeventhRows12",
 "P196.Direct196Overflow.Prefix101001SeventhRows13",
 "P196.Direct196Overflow.Prefix101001SeventhRows14",
 "P196.Direct196Overflow.Prefix101001SeventhRows15",
 "P196.Direct196Overflow.Prefix101001SeventhShortBase",
 "P196.Direct196Overflow.Prefix101001SeventhShortSlices0",
 "P196.Direct196Overflow.Prefix101001SeventhShortSlices1",
 "P196.Direct196Overflow.Prefix101001SeventhShortSlices2",
 "P196.Direct196Overflow.Prefix101001SeventhShortSlices3",
 "P196.Direct196Overflow.Prefix101001SeventhShortSlices4",
 "P196.Direct196Overflow.Prefix101001SeventhShortSlices5",
 "P196.Direct196Overflow.Prefix101001SeventhShortSlices6",
 "P196.Direct196Overflow.Prefix101001SeventhShortSlices7",
 "P196.Direct196Overflow.Prefix101001SeventhShortSlices8",
 "P196.Direct196Overflow.Prefix101001SeventhShortSlices9",
 "P196.Direct196Overflow.Prefix101001SeventhShort",
 "P196.Direct196Overflow.Prefix101001Seventh",
 "P196.Direct196Overflow.SeventhBoundary",
 "P196.Direct196Overflow.ZeroGapCoverage",
 "P196.Direct196Overflow.ZeroGap196",
 "P196.Direct196Overflow.ZeroGapBImageWidth",
 "P196.Direct196Overflow.ZeroGap196Strong",
 "P196.Direct196Overflow.ZeroGapASecond",
 "P196.Direct196Overflow.ZeroGapASecondActual",
 "P196.Direct196Nongrowth.FiveSmallIncoming",
 "P196.Direct196Nongrowth.TwoTenTwelveIncoming",
 "P196.Actual196NongrowthAdjacency.GrowingNineUpperCutBoundary",
 "P196.Actual196NongrowthAdjacency.OuterOneThreeColumnImage",
 "P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal",
 "P196.Actual196NongrowthAdjacency.ReturnedNineFourteenIncomingProfile",
 "P196.Actual196NongrowthAdjacency.NineFourteenTenTwoIncomingProfile",
 "P196.Actual196NongrowthAdjacency.OneNineTwelveIncomingProfile",
 "P196.Actual196NongrowthAdjacency.TenEightFourObstruction",
 "P196.Actual196NongrowthAdjacency.TenSeventeenThirteenObstruction",
 "P196.Actual196NongrowthAdjacency.OneNineTwelveOffDiagonalIncomingProfile",
 "P196.Actual196NongrowthAdjacency.TwelveSevenNineAffineIncomingProfile",
 "P196.Actual196NongrowthAdjacency.ThreeTenFourteenAffineIncomingProfile",
 "P196.Actual196NongrowthAdjacency.ThreeTenFourteenSelectedIncomingProfile",
 "P196.Actual196NongrowthAdjacency.SixThreeNineIncomingProfile",
 "P196.Actual196NongrowthAdjacency.SixThreeFourteenFourPredecessorProfile",
 "P196.Actual196NongrowthAdjacency.ThreeFourFourIncomingObstruction",
 "P196.Actual196NongrowthAdjacency.FiveNineSmallIncomingProfile",
 "P196.Actual196NongrowthAdjacency.FiveNineUpperSmallIncomingProfile",
 "P196.Actual196NongrowthAdjacency.FiveNineNineIncomingProfile",
 "P196.Actual196NongrowthAdjacency.SixteenNineSmallFivePredecessorProfile",
 "P196.Actual196NongrowthAdjacency.ThreeTenFourteenAcceptedContinuations",
 "P196.Actual196NongrowthAdjacency.ThreeTenFourteenClockCompleteContinuations",
 "P196.Actual196NongrowthAdjacency.ThreeTenFourteenFiveNineContinuations",
 "P196.Actual196NongrowthAdjacency.SixteenNineSmallClockCompleteProfile",
 "P196.Actual196NongrowthAdjacency.TenEightThirteenIncomingProfile",
 "P196.Actual196NongrowthAdjacency.EighteenEighteenFourWidthFiveObstruction",
 "P196.Actual196NongrowthAdjacency.TenSeventeenFourIncomingProfile",
 "P196.Actual196NongrowthAdjacency.TenNineOneIncomingProfile",
 "P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction",
 "P196.Prefix10171.Branch1279.PhysicalTransport",
 "P196.Actual196NongrowthAdjacency.ThreeTenFourteenFiveNineGrowthRefinement",
 "P196.Actual196NongrowthAdjacency.ThreeTenFourteenGrowingBitZeroFourthProfile",
 "P196.Actual196NongrowthAdjacency.ThreeTenFourteenFiveNineNongrowingSelection"
]
EXPECTED_WIDTH_ELEVEN_MODULES=["P196.Actual196NongrowthAdjacency.Actual196WidthElevenProfile"]
EXPECTED_WIDTH_ELEVEN_CASES=["run-52189351223"]
EXPECTED_UNION118_MODULES=EXPECTED_UNION117_MODULES+EXPECTED_WIDTH_ELEVEN_MODULES
EXPECTED_SMALL_FOURTH_MODULES=["P196.Actual196NongrowthAdjacency.TwoFourteenFourteenSmallFourthIncoming"]
EXPECTED_SMALL_FOURTH_CASES=["run-52201256345"]
EXPECTED_UNION119_MODULES=EXPECTED_UNION118_MODULES+EXPECTED_SMALL_FOURTH_MODULES
EXPECTED_NATIVE119_THREE_MODULES=["P196.Actual196NongrowthAdjacency.TwoFourteenFourteenZeroBranchFourthSelection","P196.Actual196NongrowthAdjacency.OneNineTwelveThreePredecessorProfile","P196.Actual196NongrowthAdjacency.SixteenNineSmallOldestGrowthSelection"]
EXPECTED_NATIVE119_CASES=["run-52209428152"]
EXPECTED_UNION122_MODULES=EXPECTED_UNION119_MODULES+EXPECTED_NATIVE119_THREE_MODULES
EXPECTED_TASK16_MODULES=["P196.Actual196NongrowthAdjacency.OneSixHighThirdIncomingBound"]
EXPECTED_TASK16_CASES=["run-52229843513"]
EXPECTED_UNION123_MODULES=EXPECTED_UNION122_MODULES+EXPECTED_TASK16_MODULES
EXPECTED_TASK32_MODULES=["P196.Actual196NongrowthAdjacency.OneSixFourteenEightIncoming"]
EXPECTED_TASK32_CASES=["run-52250630316"]
EXPECTED_UNION124_MODULES=EXPECTED_UNION123_MODULES+EXPECTED_TASK32_MODULES
EXPECTED_TASK19_TASK26_MODULES=["P196.Actual196NongrowthAdjacency.NongrowingReturnObstructions","P196.Actual196NongrowthAdjacency.FiveTwoNineReturnFrontier"]
EXPECTED_TASK19_TASK26_CASES=["run-52289908648"]
EXPECTED_UNION126_MODULES=EXPECTED_UNION124_MODULES+EXPECTED_TASK19_TASK26_MODULES
EXPECTED_FOURTH_FOUR_THREE_MODULES=["P196.Actual196NongrowthAdjacency.TwoTenFifteenFourReturnFrontier","P196.Actual196NongrowthAdjacency.TenFourThreeNineObstruction","P196.Actual196NongrowthAdjacency.TwoTenFifteenFourLowSecondSelection"]
EXPECTED_FOURTH_FOUR_THREE_CASES=["run-52347558013"]
EXPECTED_UNION129_MODULES=EXPECTED_UNION126_MODULES+EXPECTED_FOURTH_FOUR_THREE_MODULES
EXPECTED_UPPER_FOURTH_THREE_MODULES=["P196.Actual196NongrowthAdjacency.TenFourThreeUpperBoundSelection","P196.Actual196NongrowthAdjacency.TenThirteenThreeNineObstruction","P196.Actual196NongrowthAdjacency.TwoTenFifteenFourFourthSelection"]
EXPECTED_UPPER_FOURTH_THREE_CASES=["run-52362779322"]
EXPECTED_UNION132_MODULES=EXPECTED_UNION129_MODULES+EXPECTED_UPPER_FOURTH_THREE_MODULES
EXPECTED_ZERO_ARM_INCOMING_MODULES=["P196.Actual196NongrowthAdjacency.ZeroArmIncomingObstructions"]
EXPECTED_ZERO_ARM_INCOMING_CASES=["run-52385031878"]
EXPECTED_UNION133_MODULES=EXPECTED_UNION132_MODULES+EXPECTED_ZERO_ARM_INCOMING_MODULES
EXPECTED_RETURN_FRONTIER_FIVE_MODULES=[
 "P196.Actual196NongrowthAdjacency.ZeroArmHighSecondChainObstruction",
 "P196.Actual196NongrowthAdjacency.OneFiveTwelveNineIncoming",
 "P196.Actual196NongrowthAdjacency.TenThirteenEightReturnObstruction",
 "P196.Actual196NongrowthAdjacency.TenThirteenSixteenReturnFrontier",
 "P196.Actual196NongrowthAdjacency.TenThirteenSevenFourthSeventeenLowerBound"
]
EXPECTED_RETURN_FRONTIER_FIVE_CASES=["run-52400079200"]
EXPECTED_UNION138_MODULES=EXPECTED_UNION133_MODULES+EXPECTED_RETURN_FRONTIER_FIVE_MODULES
EXPECTED_TASK33_MODULES=["P196.Actual196NongrowthAdjacency.OneSixFourteenEightReturnObstruction"]
EXPECTED_TASK33_CASES=["run-52270398887"]
EXPECTED_UNION139_MODULES=EXPECTED_UNION138_MODULES+EXPECTED_TASK33_MODULES
EXPECTED_TASK51_HIGH_FAMILY_MODULES=["P196.Actual196NongrowthAdjacency.FourThirteenElevenOneIncoming","P196.Actual196NongrowthAdjacency.FourteenTwoElevenReturnObstruction"]
EXPECTED_TASK51_HIGH_FAMILY_CASES=["run-52428315379"]
EXPECTED_UNION141_MODULES=EXPECTED_UNION139_MODULES+EXPECTED_TASK51_HIGH_FAMILY_MODULES
EXPECTED_SELECTED_HISTORY_SEVEN_MODULES=[
 "P196.Actual196NongrowthAdjacency.TwoEightFourSixteenThirdLowerBounds",
 "P196.Actual196NongrowthAdjacency.TenTwoSevenSixteenIncomingCover",
 "P196.Actual196NongrowthAdjacency.NineTwelveFourThirteenIncomingCover",
 "P196.Actual196NongrowthAdjacency.TenTwoSevenSixteenActualGrowingSelection",
 "P196.Actual196NongrowthAdjacency.NineTwelveFourThirteenGrowingSelection",
 "P196.Actual196NongrowthAdjacency.NineSevenSixteenLargeFourthReturnFrontier",
 "P196.Actual196NongrowthAdjacency.ThirteenSixFifteenLowSecond"
]
EXPECTED_OLD_MODULES=EXPECTED_UNION141_MODULES+EXPECTED_SELECTED_HISTORY_SEVEN_MODULES
EXPECTED_LEGACY_MODULES=[
 "P196.Foundations.LychrelDigitSums",
 "P196.Actual196NongrowthAdjacency.GrowingNineUpperCutBoundary",
 "P196.Actual196NongrowthAdjacency.OuterOneThreeColumnImage",
 "P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal",
 "P196.Actual196NongrowthAdjacency.ReturnedNineFourteenIncomingProfile",
 "P196.Actual196NongrowthAdjacency.NineFourteenTenTwoIncomingProfile"
]
ALLOWED={"propext","Classical.choice","Quot.sound"}
FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]
CAP=8*1024**3
BUDGET=1200
CLOSURE_SHA="08e2f3d77a4fb47d1d8921d49a6177fa533dd9903f5176ab27db196c4187552a"
PROVIDER_SHA="ccf101a85fa9d5cf8c6998bf1e7264b1f71960c26d5dd7002eaf5db2f05baa59"
VERIFIER_SHA="825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9"
TARGET_DESCRIPTOR_SHA="90143ee371b0ee3139ce9f512fb277b1f4e33b5d4d361f1bf5a35233491bdd02"
RECOVERY_INPUTS_READY=True
INPUT_PINS={
 "PROJECT_CLOSURE.json": {
  "bytes": 245833,
  "sha256": "a22f5c2c6307ec3eff880b3bd97b607e1f606db3d7c71bb2f4b7d1ace33a702d",
  "git_blob": "8b32d9ba9efefa7e0421031afc3150ae178d573a"
 },
 "INTAKE.json": {
  "bytes": 3362,
  "sha256": "463032d8a26d702c4ac92bca18aee29cd24004237f7baa6b5006713afd4a4924",
  "git_blob": "31d652a462b43c22acae14f94651c06764c2b41b"
 },
 "ORIGINAL_GIT_BINDINGS.json": {
  "bytes": 62519,
  "sha256": "ea6ff6280645930542796ea416620560aaecc27d6448c05063f9af44c338020f",
  "git_blob": "c96bb23defdaf820361109ce422b1bdf7a1d6e1d"
 },
 "ADDITIONAL_ORIGINAL_IMPORTS.json": {
  "bytes": 171597,
  "sha256": "fed8f277ba6480606a69d2d099a43bbb9920e56a5309c26675964a2dcc722894",
  "git_blob": "d7c18efd961601ddb3c1c66e481610a585bfdd2f"
 },
 "restore_original_members.py": {
  "bytes": 18153,
  "sha256": "fecfeb4b872f691e90181868a3435f86413b2c3f6d3e1d06c9c51394c2ef0447",
  "git_blob": "7c1d984749a0e8a8f4a90b4087f4fe0ecc0d0014"
 },
 "restore_union91.py": {
  "bytes": 32078,
  "sha256": "09893f626f2756356d8c6633caf5a15c4311d4fd3095b4b1d5ab3fe8bf92886e",
  "git_blob": "4f4e55c8127a0da0dd345c0ba1d31ad72b202ae7"
 },
 "PROVIDER_UNION.json": {
  "bytes": 204502,
  "sha256": "2cc78f2adc4dcc0b31007d5df1606e42dfd8447526df55212ab4b0f6f7a80f07",
  "git_blob": "a8117e566a2c19a91e301e6bfae9581b5eab44cd"
 },
 "CARRIER85_MANIFEST.json": {
  "bytes": 4679,
  "sha256": "0fe2ea64ff2462a80db52cb4bef02f49de0734d7ad51c476cf3399499df352ba",
  "git_blob": "1f72a4ffb1095b03ff77fdda9a6cd2e6f259c10c"
 },
 "CARRIER85_INVENTORY.json": {
  "bytes": 111032,
  "sha256": "bdabafc2d9397caabc41396799105d1a16ce4e6756faf722f0093e2bd14ae04a",
  "git_blob": "3f02e3eb0118670b5197d325f79217d3fb2d56c2"
 },
 "CARRIER85_NATIVE_ACCEPTANCES.json": {
  "bytes": 8906,
  "sha256": "61be7355610beef7e8a76e1675d3ac2331068251017d69d69eecee46fb4e69d9",
  "git_blob": "37fef8141fab5e1de06e66f3f40f29c6085fd966"
 },
 "RECEIVING_BINDING.json": {
  "bytes": 1499,
  "sha256": "2cc1f98e49f8ffeb4de08c39c40aac541d1a81470db002e8208f5540c30f3666",
  "git_blob": "bbd59f55cc1a43209dca94aea7fd8742a52f2774"
 },
 "RECEIVED_1912.json": {
  "bytes": 9084,
  "sha256": "67f86f3857004c8e2920686e701e5900414af43bc2b9026c7cb9aca5aeb903ba",
  "git_blob": "815d6311a13405585c34812db66d25e14e903829"
 },
 "RECEIVER_EXPECTED_PLAN.json": {
  "bytes": 5709,
  "sha256": "0280380228a4cbb32be6c9cafff3a5d69add2f4d1894e2edcf728f2e92a37736",
  "git_blob": "ff96fc3db20ae308b5e80994d0a1683ffa3a5be6"
 },
 "NATIVE_1912_EXPECTED.json": {
  "bytes": 8101,
  "sha256": "e275301bb1032053cbf2a545727bff4832fa44aead36c239a6b34e5d5bd58662",
  "git_blob": "5a37da3dda9ec48c46c6fc4f6eac1a36f9f71560"
 },
 "git_origin_cache.py": {
  "bytes": 12745,
  "sha256": "341bfd78a9f8a387e44a4864f31537e1eee01d133ce155584651071e1af325d2",
  "git_blob": "faf60dc696ea99b803646359ac5ef01e1379329c"
 },
 "ORIGIN_CACHE_BINDING.json": {
  "bytes": 5344,
  "sha256": "b431ae3109e1037fa1d7079c078d6723232e9de40cc87db76211cb00aa4bd6b2",
  "git_blob": "adf71374c8352033e8b42a92a610a8e842e55b80"
 },
 "GIT_ORIGIN_CACHE_MANIFEST.json": {
  "bytes": 4088180,
  "sha256": "aa6d85b0eaffb5f0e9e00a90f32f590e04b057e5e055bd7f49081e03aabc3f8e",
  "git_blob": "2265c3457db40a6b928852f959221d67053cee71"
 },
 "PROVIDER_UNION138.json": {
  "bytes": 728962,
  "sha256": "c514d028e2358aa66e9e00a49c5ad302bc79513f075937ae49920c949b87625c",
  "git_blob": "68b2114fc2b0fb5f98b7709b07e406c6a8495df9"
 },
 "PROVIDER_UNION94.json": {
  "bytes": 226600,
  "sha256": "7e6ca7362437e6718d1106fdc547ebeda6d051ad2ff6673adc0782c9822ce20a",
  "git_blob": "436d77e95426d2a2dc7300fddd8aa4696c518e19"
 },
 "PROVIDER_UNION98.json": {
  "bytes": 266470,
  "sha256": "485b084d7d379beaa41641275e96ff3e963d2cc6ab972c8a66116e656ab8d877",
  "git_blob": "1f4df4cbfd4c25805c7d4d3ba20f4a0d151fd46e"
 },
 "restore_existing_git4.py": {
  "bytes": 15007,
  "sha256": "088c4c40d559a68c494a6d5876782b1e535ed6db754b75b64e60008d90ec3a21",
  "git_blob": "8e5f5f7af95405d7c11179b14199c854edf9d634"
 },
 "EXTRA_EXISTING_GIT4_PLAN.json": {
  "bytes": 218356,
  "sha256": "8b607e980c74d44a0a344a4e686bbd07c04a34c3be8bb7e85765529bc2818c55",
  "git_blob": "6e785bec87120c50bc093337ef70b7413ef26c9a"
 },
 "restore_received_git6.py": {
  "bytes": 18720,
  "sha256": "77f1724060ffc27bf471eb15fc81c3b192364aafbac7bd3b0a0b971cb2265975",
  "git_blob": "b77eef68e89f847c044a71f4146c7d6e4278eee2"
 },
 "EXTRA_RECEIVED_GIT6_PLAN.json": {
  "bytes": 42224,
  "sha256": "5e0382486ec1628886132b33c7ed48204c39307c4f5f23eb52feda7a28768b4c",
  "git_blob": "333da11d2fb456316d6247b5d5937f5b26093061"
 },
 "validate_received_originals.py": {
  "bytes": 14690,
  "sha256": "782317c559491a5fa97397cc79f037e96d630809b496661c2a4e5eef309a8eeb",
  "git_blob": "a8167954ca8451bdab4cc1f75341918e0f822349"
 },
 "received-groups/run-51978201218/CASE.json": {
  "bytes": 125857,
  "sha256": "51c705ed5b5b3d791c34aeb725b80ba9010cfbcd0f463383663c67570a19e1d2",
  "git_blob": "d23541d8a190931b97c8ea6ed3467d280c610e92"
 },
 "received-groups/run-51965385590/CASE.json": {
  "bytes": 70774,
  "sha256": "3c1f518da8798ba7c54c94bd79b8af395862737519379304673e6c6fa0b11f19",
  "git_blob": "aa4e284de9ef84c56a5cd565a995b7d0f5c00b25"
 },
 "received-groups/run-52119975011/CASE.json": {
  "bytes": 76112,
  "sha256": "58cee3d8219597aa9949d4da41be9e51af05af545b7ed06b678f7b32eae30b23",
  "git_blob": "727a4cd1cc9ae31502458b4f5e9474a419b85dbf"
 },
 "restore_received_git3.py": {
  "bytes": 21418,
  "sha256": "f006b5add2212de518a040db3f8ab8312290ef3b673793ce2f1df3246053d249",
  "git_blob": "6759ec74e280a893f5d664f3d53a1145e0c5e936"
 },
 "EXTRA_PROVIDER_RESTORATION_PLAN.json": {
  "bytes": 46874,
  "sha256": "83dd4e50b4f0235e36ff666c15b9c35b9d17007bc56090693285dbe93098cc5e",
  "git_blob": "603f683b59a1f26d7b8c0d062e52a00399c3fec5"
 },
 "SOURCE_REVIEW_SCHEMA_ALLOWLIST.json": {
  "bytes": 4332,
  "sha256": "514067c356d1a927cd5fb5925afffb1521b4470af8c0636525d92e7326606a19",
  "git_blob": "eee2081baffe7c2d66bc0ccfb31d8dbce2885fc8"
 },
 "PROVIDER_UNION104.json": {
  "bytes": 302455,
  "sha256": "a5eac0052e34bf725a07e10565cdc26a08071db1a23132f9b496a85f0074165b",
  "git_blob": "434855e46eef25b7b77528727b3dcee9b0b3f0de"
 },
 "restore_received_history6.py": {
  "bytes": 18768,
  "sha256": "e357404cb1bcef01772ebeeb6635845dc01cb52b5f263d4bf1ed983dac6a2aaf",
  "git_blob": "8e0df3c9789fe660ba3c708a4b6502112f2cd89d"
 },
 "EXTRA_RECEIVED_HISTORY6_PLAN.json": {
  "bytes": 38606,
  "sha256": "83856b722f79fc6910e7a506be68c3b9ce671902366159dff7c5fd4b12b24fa2",
  "git_blob": "74bff29daa6e95af8d018ca481344621d2380a28"
 },
 "PROVIDER_UNION110.json": {
  "bytes": 436199,
  "sha256": "7861c9bb2f1c58bd35899ddcbdf53b8dcd6723b395119fa03173d0414493ac68",
  "git_blob": "aa605d3c8b9487224eb465eecb7da3400fe251dc"
 },
 "received-history-groups/run-52155028193/CASE.json": {
  "bytes": 231327,
  "sha256": "d78e19aba577eb4c4bc39de8425c0e1231d4289633198f75b10501006937a05d",
  "git_blob": "0b708b519a18d764005ee31698089e7399504c2e"
 },
 "received-history-groups/run-52148455639/CASE.json": {
  "bytes": 63308,
  "sha256": "9c8db706d8ed7504dc1f4929f99a5375be7ba6f137d08d17ed357e1b367e8aec",
  "git_blob": "df0cd829f22221960191bacde22a44a7a314e8cd"
 },
 "restore_received_git1.py": {
  "bytes": 15686,
  "sha256": "a7be9c1649ccb8fc343bf6009a0c4c175d4179e543b33b5bfe8ab288fe05c6c2",
  "git_blob": "0d548f8e03c7f19a6c8cb412c6b607704d6ed255"
 },
 "EXTRA_RECEIVED_GIT1_PLAN.json": {
  "bytes": 10934,
  "sha256": "007d1106d90697545745dc0aa5602fb62c22a064598928742bcb27589193b315",
  "git_blob": "a257aad5f42eb903b62d658e4ce9330960ea49d3"
 },
 "RECEIVED174_ORIGINAL_CASE.json": {
  "bytes": 54985,
  "sha256": "a23952ee3b4c7002c626fabbb8d33ff493f08770c41d95a31a1907bde044f81c",
  "git_blob": "381e1091ad18abea73d9aa6ee9e66e451c52bb8e"
 },
 "PROVIDER_UNION111.json": {
  "bytes": 443865,
  "sha256": "35e9cb74c0f8f435657bee6c0dbb5aba95a9f6d8e3759c75e18f1efd00ff797f",
  "git_blob": "e2d6d791af9a353d38e9217c7f46c9074cf10310"
 },
 "restore_existing_history3.py": {
  "bytes": 30227,
  "sha256": "32bcc5bc362357e708aa5b8751b20183dc6f3c2130a9f227fbec0839d4011795",
  "git_blob": "986712e45da33b76e25aaf3f4720092445888ec7"
 },
 "EXTRA_EXISTING_HISTORY3_PLAN.json": {
  "bytes": 125378,
  "sha256": "f62c5bfa3e22f9c417ed47d5618b0c0cf3e726ac31b9304f621a05ea74c5a5ea",
  "git_blob": "3907b3b8ce941eb107d64c3fd075d2761e52f432"
 },
 "source_review_contract.py": {
  "bytes": 8695,
  "sha256": "3ea78c1ab594be73ed40530c8de15a8d91ebaa81ebcb99966909cb9e88f4d6cd",
  "git_blob": "4284e5a7adecc42581b3c445a9fbf6fc4707163a"
 },
 "FULL_TYPE_INVENTORY.json": {
  "bytes": 121531,
  "sha256": "ded5fb785e912bdef5cf0fea84950c5f761ff9102c54fa9aee25284d15eefc40",
  "git_blob": "f1e99daff89295846046faad40580fb147a1a4e1"
 },
 "PROVIDER_UNION114.json": {
  "bytes": 481771,
  "sha256": "7d4dd90f5578ff1900b85a9ffe94152f3a9908dcd4505100184e998e54666ff5",
  "git_blob": "8fd66fd2cce35274e765ee555a8cb4a54621da47"
 },
 "restore_received_native8_three.py": {
  "bytes": 18160,
  "sha256": "c02956708290af9c215c6efe4cb8cc8dc02738d936c8cc8023b994c1fc5024a0",
  "git_blob": "dfb3128485447fa1f7e59c4c87d9262a3d39e83a"
 },
 "EXTRA_RECEIVED_NATIVE8_THREE_PLAN.json": {
  "bytes": 20785,
  "sha256": "770ff7b97266557c06d9c63d2325b6d951d6fbddceb00a5a4cb18bc7bc703310",
  "git_blob": "a64bb5994e6a8027f633c9541bb12bfd695ff18a"
 },
 "received-native8-groups/run-52170111601/CASE.json": {
  "bytes": 356988,
  "sha256": "b85e6f121afddb692a4a28b6a9b086290a2fced9e78df59ff10a046b0cb632b7",
  "git_blob": "d030cea174841d849c69fe2366d9240a0b47266c"
 },
 "PROVIDER_UNION117.json": {
  "bytes": 511593,
  "sha256": "a6cdd6915e09a2da6900e38c89b0c573b9728c4ad0a61f4eb33bc9aef099259a",
  "git_blob": "33401b843290fa37d25f99cf72d23d7134eb9c30"
 },
 "restore_received_width_eleven.py": {
  "bytes": 17882,
  "sha256": "24df4d4e3e0e3d4bca3eaede2829af903f467b47ba0ea6a8213a660c9658dbfb",
  "git_blob": "03d18bcc2faef81cd00d1c2e99b55cb685925267"
 },
 "EXTRA_RECEIVED_WIDTH_ELEVEN_PLAN.json": {
  "bytes": 10944,
  "sha256": "efe4c8c961ff42f957bbbe63aeddc4b9c2b9c69c5647843688d86453b8a4e8dd",
  "git_blob": "509ea583a20b2b350e0f03ecf4cf41dd905ed2a5"
 },
 "received-width-eleven-groups/run-52189351223/CASE.json": {
  "bytes": 91732,
  "sha256": "9b754b573248b4e447759a8dac16459aa2b2b24bbd5774054ac71c9995455f53",
  "git_blob": "8f5175a9c9f812d664e1b81e1bf0a149314ca74e"
 },
 "PROVIDER_UNION118.json": {
  "bytes": 520979,
  "sha256": "39553cbb0abf300e91994186206aadc0695f4334eb01889d3937da603da32c4f",
  "git_blob": "ae81b087520f6b345b75c1ffad7a8ba6cb0d4a29"
 },
 "restore_received_small_fourth.py": {
  "bytes": 17793,
  "sha256": "d1cf289bb949fe10a88b134163dde79cf22f53c70a7412eda517a549c07702cf",
  "git_blob": "21cbc6e90f47b4631c268a3c6470b00c868a9020"
 },
 "EXTRA_RECEIVED_SMALL_FOURTH_PLAN.json": {
  "bytes": 11106,
  "sha256": "c3de39889bb542e2740cf941e1357d9ce0c0bdee4c487c962c1b363e52129f77",
  "git_blob": "2a444b247934347a0a302c0c1a57a5f3d40902a4"
 },
 "received-small-fourth-groups/run-52201256345/CASE.json": {
  "bytes": 179203,
  "sha256": "672e630d75009c3d03549893e7872ae7ac4c65c8785f361a282c95797ed3b250",
  "git_blob": "323ffba0dc05289c27e0accc13fdc78cd24ba7ff"
 },
 "PROVIDER_UNION119.json": {
  "bytes": 530941,
  "sha256": "46841d172cb7c641bfb5a6d26e90f63becfa80345ac3c9f8ed29b1eb916a11ab",
  "git_blob": "e41434112918e469dc97df05da6f7a4c64633d8b"
 },
 "restore_received_native119_three.py": {
  "bytes": 18126,
  "sha256": "464690d9f88a00ab249a2cd33e345aeb7d16c79fa66c862eecb1ecfc4697c912",
  "git_blob": "d2ec68dfaf41f29d58d89d70d71cc7ebaffb0094"
 },
 "EXTRA_RECEIVED_NATIVE119_THREE_PLAN.json": {
  "bytes": 20304,
  "sha256": "db59ab1fe53e1a611713c9c437951faf5165168ed9a685c1917c814b95f12463",
  "git_blob": "91cde15e69cf288aa9879771d55da58cf78f47de"
 },
 "received-native119-groups/run-52209428152/CASE.json": {
  "bytes": 187655,
  "sha256": "99f12b020715be85d292c288835119126cb3a07289c30b04999d511623b75d79",
  "git_blob": "ed1ff34130b7c9facf209fbdca2dcecba9103066"
 },
 "PROVIDER_UNION122.json": {
  "bytes": 560516,
  "sha256": "9f033b569f092b38c15a4b7b1501a7e1205db605b30a24d164ddfc57a17a4346",
  "git_blob": "11fe84572c2a4d7b18b9f7c6b4cb53b45110a0cb"
 },
 "restore_received_task16.py": {
  "bytes": 17791,
  "sha256": "6a92ccbb7e4df278e78e41dba6074654ce055777590f217a63012d1ffa19a097",
  "git_blob": "da48f9021c167bf8e0c136d5593904f5facb14aa"
 },
 "EXTRA_RECEIVED_TASK16_PLAN.json": {
  "bytes": 10558,
  "sha256": "a96e646f935b2d7b4977f9e84692576070e6479484ad8360a34ae75a2f638df0",
  "git_blob": "b59911f1a459fda7bd2e1cfeaa2ce5d14c859683"
 },
 "received-task16-groups/run-52229843513/CASE.json": {
  "bytes": 71517,
  "sha256": "a45f231465a761ac2ae910b58a4a0d2090daeb6eb4c6092b3fd611bb21b3068e",
  "git_blob": "c75ff8a61f52166392c3a5366590786635ee98a1"
 },
 "PROVIDER_UNION123.json": {
  "bytes": 570208,
  "sha256": "8b1d568793d69a07aaa52600bb540c6fc00a58cdd60adad3a5665a1014933d9c",
  "git_blob": "e13be4ad48ff5f9081e10ad6edc775acfd667dac"
 },
 "restore_received_task32.py": {
  "bytes": 17793,
  "sha256": "fb2aa72fb51ae92f0f67d2d519c4a37160f9975fb2b6b2a6e168bfdd08202e9f",
  "git_blob": "ec9be7795c635c8dc8f44e493b0fd864b76a2923"
 },
 "EXTRA_RECEIVED_TASK32_PLAN.json": {
  "bytes": 10320,
  "sha256": "6afbe8df05093d4e4cdbcd052b1cf25bdaeca67e87aaaadd84bd53571533d50a",
  "git_blob": "22bda248fb656e6ad75b86762ac1725098ef3c67"
 },
 "received-task32-groups/run-52250630316/CASE.json": {
  "bytes": 67895,
  "sha256": "4be9117e47b5106a7e834d7626da797792ef574ef76c1e3bb1ea997122b3eaf3",
  "git_blob": "1ccf7a072fce8999cbf109cd9c05e92d4c6d298d"
 },
 "PROVIDER_UNION124.json": {
  "bytes": 579470,
  "sha256": "e9b1a31a3e45259c582cd14135548ab6a5a794787f0869c20df992349ef464d7",
  "git_blob": "1e64cfd3e22eb5d0922fc08d6827753343c1c5e8"
 },
 "restore_received_task19_task26.py": {
  "bytes": 19985,
  "sha256": "85c2d3cb8a7bc2bcc93dbf0d22e443e0d246df8698a06f244c4cd0c17dc565ab",
  "git_blob": "0f343e8f80f1b4529efdbfa195360299bfe8a331"
 },
 "EXTRA_RECEIVED_TASK19_TASK26_PLAN.json": {
  "bytes": 15800,
  "sha256": "042a22da43d89ef6b0469be3b3971c815ece040f81eed8234acaa64651d11623",
  "git_blob": "44ad8c5d694166b548fcf071f862cd0b6663bb15"
 },
 "received-task19-task26-groups/run-52289908648/CASE.json": {
  "bytes": 120998,
  "sha256": "7721a01587a4a810dcff9071d80e231566256dee419ddfb8affbcbc607e58b43",
  "git_blob": "05aad9e66bef5d53bcdbb59c9a51de5db47d7235"
 },
 "TASK19_TASK26_TRANSPORT_EXCEPTION.json": {
  "bytes": 2409,
  "sha256": "5b46bb4ff4cc59ae132c28dc0b9e545366ab4977d354cf3bdf282158d9666569",
  "git_blob": "c0a694a7dc72aa9af3514646548fb52c16b19ce8"
 },
 "PROVIDER_UNION126.json": {
  "bytes": 601157,
  "sha256": "2d10033273b2af85868a5857ce40a2e07c9175f3266a484d2713963b7e733157",
  "git_blob": "6b96166978f4d94df5f56612a9cf4471d9af79db"
 },
 "restore_received_fourth_four_three.py": {
  "bytes": 18182,
  "sha256": "65ab5830ebd2bd0e4a02d646d8525e8ec88938f947936bdf2c59bb2e0d7b0d49",
  "git_blob": "476847157562f2ff2c15746c6a6a4192ba48b48e"
 },
 "EXTRA_RECEIVED_FOURTH_FOUR_THREE_PLAN.json": {
  "bytes": 19810,
  "sha256": "d1f39b2adbcfab946677c869e69d647cde68ae595b381eb569b34a2b89c48cf1",
  "git_blob": "f6d3e22b4249c8031750a9d0902756dd8c55a88d"
 },
 "received-fourth-four-groups/run-52347558013/CASE.json": {
  "bytes": 161079,
  "sha256": "85f889a7316801c6e11022a6fc4a43f1fbe97a916d7adf092f79e31d13e29701",
  "git_blob": "cfba5cad5080b2e0445d57d4f68f6f7a7c769b5c"
 },
 "PROVIDER_UNION129.json": {
  "bytes": 632428,
  "sha256": "a3cd7d98c0b4134def7d662193d3999677c506a4be2dce58edd243de30e0e0b4",
  "git_blob": "8a7664265c51a6f02742d426db3617ff45a309bc"
 },
 "restore_received_upper_fourth_three.py": {
  "bytes": 18124,
  "sha256": "40de48e08e2bba4ad5012d9c9dc17ccc5b14e346fe2f5346fb6e745b3f24c02c",
  "git_blob": "f9e633bb9d2a18bdc34c2c10124db96b2cb2c0be"
 },
 "EXTRA_RECEIVED_UPPER_FOURTH_THREE_PLAN.json": {
  "bytes": 19625,
  "sha256": "681f8f353deddf8fced432bb22a9680a53ee463dd9d401beec562c2b1169593d",
  "git_blob": "beb0491fa736ead00098d4df6c169667de7125e5"
 },
 "received-upper-fourth-groups/run-52362779322/CASE.json": {
  "bytes": 160698,
  "sha256": "1d518fbc0648d09b096b9249a2a713d12b907d25f8766789ebc03222297821fc",
  "git_blob": "b89c178a2bcdd04ce50e1557d63540754734eb43"
 },
 "PROVIDER_UNION132.json": {
  "bytes": 664579,
  "sha256": "8ee9258d0efbcff3a6d892c342f74a15cef3c0c4b0d3211ca548012b4e4d1458",
  "git_blob": "61404aae0c1d2ad14872b5029fc21588d822e366"
 },
 "restore_received_zero_arm_incoming.py": {
  "bytes": 17896,
  "sha256": "0d9a7678a44d4ca73f76d152a40c88b09b394454e4a9fee6bef44c11d6376646",
  "git_blob": "6144be78c4f4aecdab7722d7c95be8caaf5201f3"
 },
 "EXTRA_RECEIVED_ZERO_ARM_INCOMING_PLAN.json": {
  "bytes": 11004,
  "sha256": "03c1092b77ffc18ff9c2ab1900562cbf1288e525f74f347af7684ba87a83bc1f",
  "git_blob": "db8b384ae278c41613c68adb15516f501c823901"
 },
 "received-zero-arm-incoming-groups/run-52385031878/CASE.json": {
  "bytes": 122404,
  "sha256": "2b65d88b5d75a2e87474809c25810704cccb70ee97e0cd41a42e26fdac7e3b7f",
  "git_blob": "b7452641ab20eab56945808e700cfdec50755b37"
 },
 "PROVIDER_UNION133.json": {
  "bytes": 675738,
  "sha256": "c4f0898101849d0f564778ec777e8fa7d1878409fea992ab017fad04f02e7760",
  "git_blob": "322d29ab981cc39a1b79dd333412f3738d2706cf"
 },
 "restore_received_return_frontier_five.py": {
  "bytes": 18491,
  "sha256": "61cf1d350c39fa2226a7cbeb4445251266307cfb934ae9888b830ce5eb2aed0d",
  "git_blob": "01ea926ed84adc4aeb2e25d983cb64289967b4ed"
 },
 "EXTRA_RECEIVED_RETURN_FRONTIER_FIVE_PLAN.json": {
  "bytes": 29456,
  "sha256": "3acfe9b85d5db441a09ad3e7b007aebf8f1459114c824dc2b47493bd064740fe",
  "git_blob": "fb3a9817c5a842718d9709e7407fa768cab0fa7a"
 },
 "received-return-frontier-five-groups/run-52400079200/CASE.json": {
  "bytes": 273307,
  "sha256": "60668cce84fac33f8afb33e2617ebd540f2c16709126a3f456b69b78ebe60732",
  "git_blob": "6f68a9a6f990e3b722385eec1520c3762d736f4e"
 },
 "PROVIDER_UNION139.json": {
  "bytes": 740597,
  "sha256": "eec714b83433b00e1a6fe9d5d4542642435599761f4efb77ad388cbd76b456d6",
  "git_blob": "8ec4e314e36e41f47ab6306cac584f46e9ca5118"
 },
 "restore_received_task33.py": {
  "bytes": 19174,
  "sha256": "c9143e19f7eaaed4f98f191ea4fa45451975a80a7b91c79641d485f02cfc16f3",
  "git_blob": "c5eb4ebbe5032d80a1305ef3718af1ad6baf222c"
 },
 "EXTRA_RECEIVED_TASK33_PLAN.json": {
  "bytes": 11042,
  "sha256": "5bc322558e292d39fae0558009ee83b52bbe671f0373f03906e986c79919ad35",
  "git_blob": "c55b118e8dc464f0176ebb7ba5314995c85b36a5"
 },
 "received-task33-groups/run-52270398887/CASE.json": {
  "bytes": 69980,
  "sha256": "004fdafc4dfc210709f56a21b32bb681e385ff94145e2f2567d268c42ee18df3",
  "git_blob": "daa0172f424beb5092b56da6245c2e312ec49346"
 },
 "TASK33_CONTEXT_SUBSET.json": {
  "bytes": 90621,
  "sha256": "14f40fb42379f23df73c749388a718d0991ee7ec7aca4d54880254e30c220449",
  "git_blob": "be5be5d1018d63885f98060ed9676e941a1373fb"
 },
 "PROVIDER_UNION141.json": {
  "bytes": 763163,
  "sha256": "92f28578c3423438d87927dbe3cfd0730b527c0adec6740fcbfa152002a529a8",
  "git_blob": "fab4600850c4b08c1a29fb6b4f18821ecb3106b4"
 },
 "EXTRA_RECEIVED_TASK51_HIGH_FAMILY_PLAN.json": {
  "bytes": 15873,
  "sha256": "ef6a81660acecb072672cb3f4fdab8c7b801a6fc1f27c8ebc9da5213966511d1",
  "git_blob": "df099e8e81a601f366fd752072455844696e6056"
 },
 "received-task51-high-family-groups/run-52428315379/CASE.json": {
  "bytes": 154895,
  "sha256": "d5658608ec4efbde9c274ca1039c14b08148a7f6976ada3b3fc854354f692226",
  "git_blob": "f331deea6797338cc027af5a035c2a1de0eaf38e"
 },
 "restore_received_task51_high_family.py": {
  "bytes": 18079,
  "sha256": "26939a7795366fac11713a7d7aca9deeaeb1e37d5b97d14a2b1c88d62e4fd90f",
  "git_blob": "6fbb1ffbe982fa36d02166355c7a59637108b6e7"
 },
 "restore_selected_history_seven.py": {
  "bytes": 29944,
  "sha256": "54b0bcc549d5b06cacbacc2ad817e89251bd955cd07b88c3e32a493de296a46b",
  "git_blob": "a00c11d517dbfb3a6bedd334bbd43dcfb270aa9f"
 },
 "EXTRA_RECEIVED_SELECTED_HISTORY_SIX_PLAN.json": {
  "bytes": 33900,
  "sha256": "a886222add9be53eaea575896fc4f5466cbd73eb24f37878aa5cbb87e5a84fd2",
  "git_blob": "19ebfd50edcd4dfb87f2c5f39d366904f4be4d66"
 },
 "SELECTED_HISTORY_SEVEN_PLAN.json": {
  "bytes": 18539,
  "sha256": "8ee87b4e2fc6255ab56efe38b92b03e2219fd6544bb1996f73a6e21bee67075a",
  "git_blob": "07296da4639c03bfc1cf3afb0798373220a854bd"
 },
 "PROVIDER_UNION147.json": {
  "bytes": 828069,
  "sha256": "cae13590603326883d651bb130386c46f692dc038dfe34dfef86796f791983b2",
  "git_blob": "b3cf84c59d5b91c9fb9e97ad2f1c19c82e806c69"
 },
 "PROVIDER_UNION148.json": {
  "bytes": 844321,
  "sha256": "e24cf6f6087eb8a8a8b7ca26cf6b4fee52040688c54ca850615f72e4b3a48187",
  "git_blob": "3560a8d34f4c92e444e512b4b810bc7b2416ce01"
 },
 "received-selected-history-six-groups/run-52449463788/CASE.json": {
  "bytes": 389331,
  "sha256": "7afc1bfaafcb7e834bea5c51a9cf02978780d8e26fc4cf5f4cbfc2eca87b3e1e",
  "git_blob": "a19781ea24cdd2a164afc185866e4fa559517014"
 }
}
CONTROL_PATHS=("tools/verify.py","tools/lean_source.py","lean/lean-toolchain",
 "lean/lakefile.toml","lean/lake-manifest.json","lean/registry.json",".github/workflows/verify.yml")
CONTROL_FILES=[
 "scope.json",
 "PROJECT_CLOSURE.json",
 "FULL_TYPE_INVENTORY.json",
 "ORIGINAL_GIT_BINDINGS.json",
 "INTAKE.json",
 "ADDITIONAL_ORIGINAL_IMPORTS.json",
 "restore_original_members.py",
 "minimal-dependency-closure.json",
 "original92_SHA256SUMS.json",
 "original-foundation-acceptance.json",
 "original_provider.py",
 "prepare_next_history_gate.py",
 "research-serotine95-next-history.yml.txt",
 "PROVIDER_UNION.json",
 "CARRIER85_MANIFEST.json",
 "CARRIER85_INVENTORY.json",
 "CARRIER85_NATIVE_ACCEPTANCES.json",
 "RECEIVING_BINDING.json",
 "RECEIVED_1912.json",
 "RECEIVER_EXPECTED_PLAN.json",
 "NATIVE_1912_EXPECTED.json",
 "restore_union91.py",
 "CONTROL_DELTA.json",
 "FUNCTION_BINDINGS.json",
 "AUTHOR_CHECKS.json",
 "READINESS.json",
 "CONTROL_REVIEW_CONTRACT.json",
 "RESTORATION_CONTRACT.json",
 "RESTORATION_DELTA.json",
 "CHECKPOINT.md",
 "git_origin_cache.py",
 "ORIGIN_CACHE_BINDING.json",
 "GIT_ORIGIN_CACHE_MANIFEST.json",
 "PROVIDER_UNION94.json",
 "restore_received_git3.py",
 "EXTRA_PROVIDER_RESTORATION_PLAN.json",
 "SOURCE_REVIEW_SCHEMA_ALLOWLIST.json",
 "PROVIDER_UNION98.json",
 "PROVIDER_UNION104.json",
 "restore_existing_git4.py",
 "EXTRA_EXISTING_GIT4_PLAN.json",
 "restore_received_git6.py",
 "EXTRA_RECEIVED_GIT6_PLAN.json",
 "validate_received_originals.py",
 "received-groups/run-51978201218/CASE.json",
 "received-groups/run-51965385590/CASE.json",
 "received-groups/run-52119975011/CASE.json",
 "PROVIDER_UNION114.json",
 "restore_received_history6.py",
 "EXTRA_RECEIVED_HISTORY6_PLAN.json",
 "PROVIDER_UNION110.json",
 "received-history-groups/run-52155028193/CASE.json",
 "received-history-groups/run-52148455639/CASE.json",
 "restore_received_git1.py",
 "EXTRA_RECEIVED_GIT1_PLAN.json",
 "RECEIVED174_ORIGINAL_CASE.json",
 "PROVIDER_UNION111.json",
 "restore_existing_history3.py",
 "EXTRA_EXISTING_HISTORY3_PLAN.json",
 "source_review_contract.py",
 "PROVIDER_UNION117.json",
 "restore_received_native8_three.py",
 "EXTRA_RECEIVED_NATIVE8_THREE_PLAN.json",
 "received-native8-groups/run-52170111601/CASE.json",
 "PROVIDER_UNION118.json",
 "restore_received_width_eleven.py",
 "EXTRA_RECEIVED_WIDTH_ELEVEN_PLAN.json",
 "received-width-eleven-groups/run-52189351223/CASE.json",
 "PROVIDER_UNION119.json",
 "restore_received_small_fourth.py",
 "EXTRA_RECEIVED_SMALL_FOURTH_PLAN.json",
 "received-small-fourth-groups/run-52201256345/CASE.json",
 "PROVIDER_UNION122.json",
 "restore_received_native119_three.py",
 "EXTRA_RECEIVED_NATIVE119_THREE_PLAN.json",
 "received-native119-groups/run-52209428152/CASE.json",
 "PROVIDER_UNION123.json",
 "restore_received_task16.py",
 "EXTRA_RECEIVED_TASK16_PLAN.json",
 "received-task16-groups/run-52229843513/CASE.json",
 "PROVIDER_UNION124.json",
 "restore_received_task32.py",
 "EXTRA_RECEIVED_TASK32_PLAN.json",
 "received-task32-groups/run-52250630316/CASE.json",
 "PROVIDER_UNION126.json",
 "restore_received_task19_task26.py",
 "EXTRA_RECEIVED_TASK19_TASK26_PLAN.json",
 "received-task19-task26-groups/run-52289908648/CASE.json",
 "TASK19_TASK26_TRANSPORT_EXCEPTION.json",
 "PROVIDER_UNION129.json",
 "restore_received_fourth_four_three.py",
 "EXTRA_RECEIVED_FOURTH_FOUR_THREE_PLAN.json",
 "received-fourth-four-groups/run-52347558013/CASE.json",
 "PROVIDER_UNION132.json",
 "restore_received_upper_fourth_three.py",
 "EXTRA_RECEIVED_UPPER_FOURTH_THREE_PLAN.json",
 "received-upper-fourth-groups/run-52362779322/CASE.json",
 "PROVIDER_UNION133.json",
 "restore_received_zero_arm_incoming.py",
 "EXTRA_RECEIVED_ZERO_ARM_INCOMING_PLAN.json",
 "received-zero-arm-incoming-groups/run-52385031878/CASE.json",
 "PROVIDER_UNION138.json",
 "restore_received_return_frontier_five.py",
 "EXTRA_RECEIVED_RETURN_FRONTIER_FIVE_PLAN.json",
 "received-return-frontier-five-groups/run-52400079200/CASE.json",
 "PROVIDER_UNION139.json",
 "restore_received_task33.py",
 "EXTRA_RECEIVED_TASK33_PLAN.json",
 "received-task33-groups/run-52270398887/CASE.json",
 "TASK33_CONTEXT_SUBSET.json",
 "PROVIDER_UNION141.json",
 "restore_received_task51_high_family.py",
 "EXTRA_RECEIVED_TASK51_HIGH_FAMILY_PLAN.json",
 "received-task51-high-family-groups/run-52428315379/CASE.json",
 "sources/TwoEightHighThirdIncoming.lean.txt",
 "sources/ImportedAudit-TwoEightHighThirdIncoming.lean.txt",
 "source-reviews/TwoEightHighThirdIncoming/COMBINED_REVIEW.json",
 "sources/EighteenThreeNineNongrowingChain.lean.txt",
 "sources/ImportedAudit-EighteenThreeNineNongrowingChain.lean.txt",
 "source-reviews/EighteenThreeNineNongrowingChain/COMBINED_REVIEW.json",
 "sources/EighteenThreeNineHighBranchNongrowing.lean.txt",
 "sources/ImportedAudit-EighteenThreeNineHighBranchNongrowing.lean.txt",
 "source-reviews/EighteenThreeNineHighBranchNongrowing/COMBINED_REVIEW.json",
 "sources/TwoFiveSevenEightGrowingIncoming.lean.txt",
 "sources/ImportedAudit-TwoFiveSevenEightGrowingIncoming.lean.txt",
 "source-reviews/TwoFiveSevenEightGrowingIncoming/COMBINED_REVIEW.json",
 "sources/ElevenTwelveLowSecondSelection.lean.txt",
 "sources/ImportedAudit-ElevenTwelveLowSecondSelection.lean.txt",
 "source-reviews/ElevenTwelveLowSecondSelection/COMBINED_REVIEW.json",
 "sources/ElevenThreeFourteenHighThirdSelection.lean.txt",
 "sources/ImportedAudit-ElevenThreeFourteenHighThirdSelection.lean.txt",
 "source-reviews/ElevenThreeFourteenHighThirdSelection/COMBINED_REVIEW.json",
 "sources/TwoFiveEightZeroCutFourthProfile.lean.txt",
 "sources/ImportedAudit-TwoFiveEightZeroCutFourthProfile.lean.txt",
 "source-reviews/TwoFiveEightZeroCutFourthProfile/COMBINED_REVIEW.json",
 "sources/FourTenFourteenZeroCutWidth.lean.txt",
 "sources/ImportedAudit-FourTenFourteenZeroCutWidth.lean.txt",
 "source-reviews/FourTenFourteenZeroCutWidth/COMBINED_REVIEW.json",
 "sources/ThirteenSixEightSeventeenIncoming.lean.txt",
 "sources/ImportedAudit-ThirteenSixEightSeventeenIncoming.lean.txt",
 "source-reviews/ThirteenSixEightSeventeenIncoming/COMBINED_REVIEW.json",
 "restore_selected_history_seven.py",
 "EXTRA_RECEIVED_SELECTED_HISTORY_SIX_PLAN.json",
 "SELECTED_HISTORY_SEVEN_PLAN.json",
 "PROVIDER_UNION147.json",
 "PROVIDER_UNION148.json",
 "received-selected-history-six-groups/run-52449463788/CASE.json"
]
EXECUTABLE_INPUT_FILES=[
 "PROJECT_CLOSURE.json",
 "FULL_TYPE_INVENTORY.json",
 "ORIGINAL_GIT_BINDINGS.json",
 "INTAKE.json",
 "ADDITIONAL_ORIGINAL_IMPORTS.json",
 "restore_original_members.py",
 "minimal-dependency-closure.json",
 "original92_SHA256SUMS.json",
 "original-foundation-acceptance.json",
 "original_provider.py",
 "prepare_next_history_gate.py",
 "research-serotine95-next-history.yml.txt",
 "PROVIDER_UNION.json",
 "CARRIER85_MANIFEST.json",
 "CARRIER85_INVENTORY.json",
 "CARRIER85_NATIVE_ACCEPTANCES.json",
 "RECEIVING_BINDING.json",
 "RECEIVED_1912.json",
 "RECEIVER_EXPECTED_PLAN.json",
 "NATIVE_1912_EXPECTED.json",
 "restore_union91.py",
 "git_origin_cache.py",
 "ORIGIN_CACHE_BINDING.json",
 "GIT_ORIGIN_CACHE_MANIFEST.json",
 "PROVIDER_UNION94.json",
 "restore_received_git3.py",
 "EXTRA_PROVIDER_RESTORATION_PLAN.json",
 "SOURCE_REVIEW_SCHEMA_ALLOWLIST.json",
 "PROVIDER_UNION98.json",
 "PROVIDER_UNION104.json",
 "restore_existing_git4.py",
 "EXTRA_EXISTING_GIT4_PLAN.json",
 "restore_received_git6.py",
 "EXTRA_RECEIVED_GIT6_PLAN.json",
 "validate_received_originals.py",
 "received-groups/run-51978201218/CASE.json",
 "received-groups/run-51965385590/CASE.json",
 "received-groups/run-52119975011/CASE.json",
 "PROVIDER_UNION114.json",
 "restore_received_history6.py",
 "EXTRA_RECEIVED_HISTORY6_PLAN.json",
 "PROVIDER_UNION110.json",
 "received-history-groups/run-52155028193/CASE.json",
 "received-history-groups/run-52148455639/CASE.json",
 "restore_received_git1.py",
 "EXTRA_RECEIVED_GIT1_PLAN.json",
 "RECEIVED174_ORIGINAL_CASE.json",
 "PROVIDER_UNION111.json",
 "restore_existing_history3.py",
 "EXTRA_EXISTING_HISTORY3_PLAN.json",
 "source_review_contract.py",
 "PROVIDER_UNION117.json",
 "restore_received_native8_three.py",
 "EXTRA_RECEIVED_NATIVE8_THREE_PLAN.json",
 "received-native8-groups/run-52170111601/CASE.json",
 "PROVIDER_UNION118.json",
 "restore_received_width_eleven.py",
 "EXTRA_RECEIVED_WIDTH_ELEVEN_PLAN.json",
 "received-width-eleven-groups/run-52189351223/CASE.json",
 "PROVIDER_UNION119.json",
 "restore_received_small_fourth.py",
 "EXTRA_RECEIVED_SMALL_FOURTH_PLAN.json",
 "received-small-fourth-groups/run-52201256345/CASE.json",
 "PROVIDER_UNION122.json",
 "restore_received_native119_three.py",
 "EXTRA_RECEIVED_NATIVE119_THREE_PLAN.json",
 "received-native119-groups/run-52209428152/CASE.json",
 "PROVIDER_UNION123.json",
 "restore_received_task16.py",
 "EXTRA_RECEIVED_TASK16_PLAN.json",
 "received-task16-groups/run-52229843513/CASE.json",
 "PROVIDER_UNION124.json",
 "restore_received_task32.py",
 "EXTRA_RECEIVED_TASK32_PLAN.json",
 "received-task32-groups/run-52250630316/CASE.json",
 "PROVIDER_UNION126.json",
 "restore_received_task19_task26.py",
 "EXTRA_RECEIVED_TASK19_TASK26_PLAN.json",
 "received-task19-task26-groups/run-52289908648/CASE.json",
 "TASK19_TASK26_TRANSPORT_EXCEPTION.json",
 "PROVIDER_UNION129.json",
 "restore_received_fourth_four_three.py",
 "EXTRA_RECEIVED_FOURTH_FOUR_THREE_PLAN.json",
 "received-fourth-four-groups/run-52347558013/CASE.json",
 "PROVIDER_UNION132.json",
 "restore_received_upper_fourth_three.py",
 "EXTRA_RECEIVED_UPPER_FOURTH_THREE_PLAN.json",
 "received-upper-fourth-groups/run-52362779322/CASE.json",
 "PROVIDER_UNION133.json",
 "restore_received_zero_arm_incoming.py",
 "EXTRA_RECEIVED_ZERO_ARM_INCOMING_PLAN.json",
 "received-zero-arm-incoming-groups/run-52385031878/CASE.json",
 "PROVIDER_UNION138.json",
 "restore_received_return_frontier_five.py",
 "EXTRA_RECEIVED_RETURN_FRONTIER_FIVE_PLAN.json",
 "received-return-frontier-five-groups/run-52400079200/CASE.json",
 "PROVIDER_UNION139.json",
 "restore_received_task33.py",
 "EXTRA_RECEIVED_TASK33_PLAN.json",
 "received-task33-groups/run-52270398887/CASE.json",
 "TASK33_CONTEXT_SUBSET.json",
 "PROVIDER_UNION141.json",
 "restore_received_task51_high_family.py",
 "EXTRA_RECEIVED_TASK51_HIGH_FAMILY_PLAN.json",
 "received-task51-high-family-groups/run-52428315379/CASE.json",
 "sources/TwoEightHighThirdIncoming.lean.txt",
 "sources/ImportedAudit-TwoEightHighThirdIncoming.lean.txt",
 "source-reviews/TwoEightHighThirdIncoming/COMBINED_REVIEW.json",
 "sources/EighteenThreeNineNongrowingChain.lean.txt",
 "sources/ImportedAudit-EighteenThreeNineNongrowingChain.lean.txt",
 "source-reviews/EighteenThreeNineNongrowingChain/COMBINED_REVIEW.json",
 "sources/EighteenThreeNineHighBranchNongrowing.lean.txt",
 "sources/ImportedAudit-EighteenThreeNineHighBranchNongrowing.lean.txt",
 "source-reviews/EighteenThreeNineHighBranchNongrowing/COMBINED_REVIEW.json",
 "sources/TwoFiveSevenEightGrowingIncoming.lean.txt",
 "sources/ImportedAudit-TwoFiveSevenEightGrowingIncoming.lean.txt",
 "source-reviews/TwoFiveSevenEightGrowingIncoming/COMBINED_REVIEW.json",
 "sources/ElevenTwelveLowSecondSelection.lean.txt",
 "sources/ImportedAudit-ElevenTwelveLowSecondSelection.lean.txt",
 "source-reviews/ElevenTwelveLowSecondSelection/COMBINED_REVIEW.json",
 "sources/ElevenThreeFourteenHighThirdSelection.lean.txt",
 "sources/ImportedAudit-ElevenThreeFourteenHighThirdSelection.lean.txt",
 "source-reviews/ElevenThreeFourteenHighThirdSelection/COMBINED_REVIEW.json",
 "sources/TwoFiveEightZeroCutFourthProfile.lean.txt",
 "sources/ImportedAudit-TwoFiveEightZeroCutFourthProfile.lean.txt",
 "source-reviews/TwoFiveEightZeroCutFourthProfile/COMBINED_REVIEW.json",
 "sources/FourTenFourteenZeroCutWidth.lean.txt",
 "sources/ImportedAudit-FourTenFourteenZeroCutWidth.lean.txt",
 "source-reviews/FourTenFourteenZeroCutWidth/COMBINED_REVIEW.json",
 "sources/ThirteenSixEightSeventeenIncoming.lean.txt",
 "sources/ImportedAudit-ThirteenSixEightSeventeenIncoming.lean.txt",
 "source-reviews/ThirteenSixEightSeventeenIncoming/COMBINED_REVIEW.json",
 "restore_selected_history_seven.py",
 "EXTRA_RECEIVED_SELECTED_HISTORY_SIX_PLAN.json",
 "SELECTED_HISTORY_SEVEN_PLAN.json",
 "PROVIDER_UNION147.json",
 "PROVIDER_UNION148.json",
 "received-selected-history-six-groups/run-52449463788/CASE.json"
]
FREEZE_FIELDS={"status","source_commit","activation_base","root_control_review","independent_control_review"}

_ORIGIN_CACHE=None

def sha(data):
    return hashlib.sha256(data).hexdigest()

def digest(path):
    h=hashlib.sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda:stream.read(1024*1024),b""): h.update(block)
    return h.hexdigest()

def git(*args):
    return subprocess.check_output(["git","-C",str(ROOT),*args])

def is_hex(value,length):
    return isinstance(value,str) and re.fullmatch("[0-9a-f]{"+str(length)+"}",value) is not None

def relative(value):
    assert isinstance(value,str) and value
    path=PurePosixPath(value)
    assert not path.is_absolute() and ".." not in path.parts and "\\" not in value
    return Path(*path.parts)

def put(path,data):
    path=Path(path)
    path.parent.mkdir(parents=True,exist_ok=True)
    if path.exists():
        assert path.read_bytes()==data, "refusing to replace prior evidence: "+str(path)
    else:
        path.write_bytes(data)

def record(name,value):
    put(EVIDENCE/relative(name),(json.dumps(value,indent=2,sort_keys=True)+"\n").encode())

def check(path,pin,size=None):
    path=Path(path)
    assert path.is_file() and not path.is_symlink()
    if size is not None: assert path.stat().st_size==size,str(path)
    assert digest(path)==pin,str(path)

def file_binding(path):
    return {"bytes":Path(path).stat().st_size,"sha256":digest(path)}

def module_path(module,suffix):
    assert re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*",module)
    return Path(*module.split(".")).with_suffix(suffix)

def contains_node(value,wanted):
    if value==wanted: return True
    if isinstance(value,dict): return any(contains_node(v,wanted) for v in value.values())
    if isinstance(value,list): return any(contains_node(v,wanted) for v in value)
    return False

def canonical_json(value):
    return json.dumps(value,sort_keys=True,separators=(",",":"),ensure_ascii=True).encode()


def origin_cache():
    global _ORIGIN_CACHE
    if _ORIGIN_CACHE is None:
        path=HERE/"git_origin_cache.py"
        pin=INPUT_PINS["git_origin_cache.py"]
        check(path,pin["sha256"],pin["bytes"])
        assert git("rev-parse","HEAD:"+str(path.relative_to(ROOT))).decode().strip()==pin["git_blob"]
        spec=importlib.util.spec_from_file_location("r95_exact_origin_cache",path)
        module=importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        _ORIGIN_CACHE=module.load(ROOT,HERE,INPUT_PINS["ORIGIN_CACHE_BINDING.json"],INPUT_PINS["GIT_ORIGIN_CACHE_MANIFEST.json"])
    return _ORIGIN_CACHE


def load_scope(armed=True):
    scope=json.loads(SCOPE.read_text())
    assert scope["schema"]=="p196-next-nine-selected-history-fixed-scope-v1"
    assert [t["module"] for t in scope["targets"]]==EXPECTED_MODULES
    assert [e for t in scope["targets"] for e in t["endpoints"]]==EXPECTED_ENDPOINTS
    assert sha(canonical_json(scope["targets"]))==TARGET_DESCRIPTOR_SHA
    assert scope["new_module_count"]==9 and scope["new_endpoint_count"]==22
    assert scope["old_module_count"]==scope["provider_union_count"]==148 and scope["new_native_stages"]==27
    assert scope["legacy_module_count"]==6 and scope["legacy_graft_count"]==111
    assert scope["receiver_original_requests_in_this_gate"]==0 and scope["receiving_binding_required"] is True
    assert scope["extra3_restoration_binding_pending"] is False
    assert scope["existing4_restoration_binding_pending"] is False and scope["received6_restoration_binding_pending"] is False
    assert scope["portable_provider_ready_count"]==148
    assert scope["selected_history_seven_restoration_binding_pending"] is False
    assert scope["received_history6_restoration_binding_pending"] is False
    assert scope["received174_restoration_binding_pending"] is False and scope["existing_history3_restoration_binding_pending"] is False
    assert scope["received_native8_three_restoration_binding_pending"] is False
    assert scope["received_width_eleven_restoration_binding_pending"] is False
    assert scope["received_small_fourth_restoration_binding_pending"] is False
    assert scope["received_native119_three_restoration_binding_pending"] is False
    assert scope["received_task16_restoration_binding_pending"] is False, "BLOCKED: accepted Task16 receiving is incomplete"
    assert scope["received_task32_restoration_binding_pending"] is False, "BLOCKED: accepted Task32 receiving is incomplete"
    assert scope["received_task19_task26_restoration_binding_pending"] is False, "BLOCKED: accepted Task19/Task26 receiving is incomplete"
    assert scope["received_fourth_four_three_restoration_binding_pending"] is False, "BLOCKED: accepted fourth-four three receiving is incomplete"
    assert scope["received_upper_fourth_three_restoration_binding_pending"] is False, "BLOCKED: accepted upper-fourth three receiving is incomplete"
    assert scope["received_zero_arm_incoming_restoration_binding_pending"] is False, "BLOCKED: accepted zero-arm incoming receiving is incomplete"
    assert scope["received_return_frontier_five_restoration_binding_pending"] is False, "BLOCKED: accepted return-frontier five receiving is incomplete"
    assert scope["received_task33_restoration_binding_pending"] is False, "BLOCKED: accepted Task33 receiving is incomplete"
    assert scope["received_task51_high_family_restoration_binding_pending"] is False, "BLOCKED: accepted Task51/high-family receiving is incomplete"
    assert scope["task33_selected_or_imported"] is True and scope["task33_acceptance_separate"] is False
    assert scope["origin_cache_snapshot_binding_pending"] is False
    assert scope["pending124_dependencies"]==scope["pending126_dependencies"]==scope["pending129_dependencies"]==scope["pending132_dependencies"]==scope["pending133_dependencies"]==scope["pending138_dependencies"]==scope["pending139_dependencies"]==scope["pending141_dependencies"]==[] and scope["activation_branch"]==BRANCH
    assert scope["canonical_verifier_invoked"] is False
    assert scope["target_sources_unchanged"] is True and scope["authentic_original_receipt_binding"] is True
    assert scope["mode"]=="standalone-strict-compile-official-same-object-replay-expanded-type-and-axiom-audit"
    for key in ("old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries"):
        assert scope[key]==0
    if armed:
        assert RECOVERY_INPUTS_READY is True, "BLOCKED: source-only recovery checkpoint is incomplete"
        assert scope["status"]=="FROZEN", "BLOCKED: fixed nine-module scope is not frozen"
        assert scope["source_api_review"]=="SOURCE_API_PASS_NATIVE_PENDING"
        assert is_hex(scope["activation_base"],40) and is_hex(scope["source_commit"],40)
        assert isinstance(scope["root_control_review"],dict), "BLOCKED: Root control review is pending"
        assert isinstance(scope["independent_control_review"],dict), "BLOCKED: independent control review is pending"
    return scope


def review_bytes(pin,historical=False):
    assert is_hex(pin["commit"],40) and is_hex(pin["sha256"],64) and is_hex(pin["git_blob"],40)
    origin=pin["commit"]+":"+str(relative(pin["path"]))
    raw=origin_cache().read(pin,pin["bytes"]) if historical else git("show",origin)
    assert len(raw)==pin["bytes"] and sha(raw)==pin["sha256"]
    if not historical:
        assert git("rev-parse",origin).decode().strip()==pin["git_blob"]
    if pin.get("local_file") is not None:
        path=HERE/relative(pin["local_file"])
        assert path.read_bytes()==raw
        assert git("rev-parse","HEAD:"+str(path.relative_to(ROOT))).decode().strip()==pin["git_blob"]
    return raw


def bind_control_review(pin,scope,label):
    raw=review_bytes(pin)
    review=json.loads(raw)
    assert review["schema"]=="p196-next-nine-selected-history-control-review-v1"
    assert review["status"]=="CONTROL_SOURCE_PASS_NATIVE_PENDING"
    assert review["reviewed_commit"]==scope["source_commit"]
    assert review["new_module_count"]==9 and review["new_endpoint_count"]==22
    assert review["old_module_count"]==148 and review["new_native_stages"]==27
    assert review["legacy_module_count"]==6 and review["legacy_graft_count"]==111
    assert review["target_descriptor_sha256"]==TARGET_DESCRIPTOR_SHA
    assert review["source_api_reviews_preserved"] is True and review["source_audit_changed"] is False
    assert review["received1912_binding_ready"] is True
    assert review["base91_restoration_preserved"] is True and review["received_git3_ready"] is True
    assert review["base94_restoration_preserved"] is True and review["existing_git4_ready"] is True and review["received_git6_ready"] is True
    assert review["literal_received_validator_preserved"] is True and review["historical_contexts_preserved"] is True
    assert review["selected_direct_dependencies_exact"] is True and review["source_review_git_aliases_strict"] is True
    assert review["extra_provider_original_authority_preserved"] is True
    assert review["source_review_schemas_exact"] is True
    assert review["base104_restoration_preserved"] is True
    assert review["received_history6_ready"] is True
    assert review["accepted174_restoration_ready"] is True
    assert review["retained94_certificate_exact"] is True
    assert review["existing_history3_ready"] is True
    assert review["canonical_prefix_trace_key_preserved"] is True
    assert review["physical_portable_inventory_exact"] is True
    assert review["source_review_representations_exact"] is True
    assert review["origin_cache_prefix_coupled"] is True
    assert review["base114_restoration_preserved"] is True
    assert review["received_native8_three_ready"] is True
    assert review["base117_restoration_preserved"] is True
    assert review["received_width_eleven_ready"] is True
    assert review["base118_restoration_preserved"] is True
    assert review["received_small_fourth_ready"] is True
    assert review["base119_restoration_preserved"] is True
    assert review["received_native119_three_ready"] is True
    assert review["base122_restoration_preserved"] is True
    assert review["received_task16_ready"] is True
    assert review["accepted_task16_import_only"] is True
    assert review["base123_restoration_preserved"] is True
    assert review["received_task32_ready"] is True
    assert review["accepted_task32_import_only"] is True
    assert review["base124_restoration_preserved"] is True
    assert review["received_task19_task26_ready"] is True
    assert review["accepted_task19_task26_import_only"] is True
    assert review["task19_task26_transport_exception_accounted"] is True
    assert review["base126_restoration_preserved"] is True
    assert review["received_fourth_four_three_ready"] is True
    assert review["accepted_fourth_four_three_import_only"] is True
    assert review["base129_restoration_preserved"] is True
    assert review["received_upper_fourth_three_ready"] is True
    assert review["accepted_upper_fourth_three_import_only"] is True
    assert review["base132_restoration_preserved"] is True
    assert review["received_zero_arm_incoming_ready"] is True
    assert review["accepted_zero_arm_incoming_import_only"] is True
    assert review["base133_restoration_preserved"] is True
    assert review["received_return_frontier_five_ready"] is True
    assert review["accepted_return_frontier_five_import_only"] is True
    assert review["base138_restoration_preserved"] is True
    assert review["received_task33_ready"] is True
    assert review["base139_restoration_preserved"] is True
    assert review["base141_restoration_preserved"] is True
    assert review["selected_history_seven_ready"] is True
    assert review["accepted_selected_history_seven_import_only"] is True
    assert review["thirteen_local_original_acceptance_exact"] is True
    assert review["received_task51_high_family_ready"] is True
    assert review["accepted_task51_high_family_import_only"] is True
    assert review["task51_high_family_historical139_context_exact"] is True
    assert review["accepted_task33_import_only"] is True
    assert review["task33_historical124_context_exact_subset"] is True
    assert review["separate_next2_acceptance_preserved"] is True
    assert review["source_review_snapshot_bindings_exact"] is True
    assert review["native_stage_body_preserved"] is True
    assert review["historical_origin_cache_ready"] is True
    assert review["historical_git_fetches"]==0 and review["original_authority_preserved"] is True
    assert review["blockers"]==[] and review["checks_failed"]==0 and review["checks_passed"]>0
    assert isinstance(review["reviewer"],str) and review["reviewer"].strip()
    expected={
        "controller": "prepare_next_history_gate.py",
        "original_provider": "original_provider.py",
        "workflow": "research-serotine95-next-history.yml.txt",
        "project_closure": "PROJECT_CLOSURE.json",
        "original_import_bindings": "INTAKE.json",
        "original_graft_bindings": "ORIGINAL_GIT_BINDINGS.json",
        "additional_original_imports": "ADDITIONAL_ORIGINAL_IMPORTS.json",
        "additional_original_restorer": "restore_original_members.py",
        "union_restorer": "restore_union91.py",
        "provider_union": "PROVIDER_UNION.json",
        "carrier_manifest": "CARRIER85_MANIFEST.json",
        "carrier_inventory": "CARRIER85_INVENTORY.json",
        "carrier_native_acceptances": "CARRIER85_NATIVE_ACCEPTANCES.json",
        "receiving_binding": "RECEIVING_BINDING.json",
        "received1912": "RECEIVED_1912.json",
        "receiving_expected_plan": "RECEIVER_EXPECTED_PLAN.json",
        "native1912_expected": "NATIVE_1912_EXPECTED.json",
        "origin_cache_adapter": "git_origin_cache.py",
        "origin_cache_binding": "ORIGIN_CACHE_BINDING.json",
        "origin_cache_manifest": "GIT_ORIGIN_CACHE_MANIFEST.json",
        "complete_provider_union": "PROVIDER_UNION148.json",
        "previous_provider_union": "PROVIDER_UNION94.json",
        "intermediate_provider_union": "PROVIDER_UNION98.json",
        "existing_git4_restorer": "restore_existing_git4.py",
        "existing_git4_restoration_plan": "EXTRA_EXISTING_GIT4_PLAN.json",
        "received_git6_restorer": "restore_received_git6.py",
        "received_git6_restoration_plan": "EXTRA_RECEIVED_GIT6_PLAN.json",
        "received_original_validator": "validate_received_originals.py",
        "received_case_519782": "received-groups/run-51978201218/CASE.json",
        "received_case_519653": "received-groups/run-51965385590/CASE.json",
        "received_case_521199": "received-groups/run-52119975011/CASE.json",
        "existing_git_restorer": "restore_received_git3.py",
        "existing_git_restoration_plan": "EXTRA_PROVIDER_RESTORATION_PLAN.json",
        "source_review_schema_allowlist": "SOURCE_REVIEW_SCHEMA_ALLOWLIST.json",
        "base104_provider_union": "PROVIDER_UNION104.json",
        "received_history6_restorer": "restore_received_history6.py",
        "received_history6_restoration_plan": "EXTRA_RECEIVED_HISTORY6_PLAN.json",
        "received_history6_provider_union": "PROVIDER_UNION110.json",
        "received_history_case_521550": "received-history-groups/run-52155028193/CASE.json",
        "received_history_case_521484": "received-history-groups/run-52148455639/CASE.json",
        "received174_restorer": "restore_received_git1.py",
        "received174_restoration_plan": "EXTRA_RECEIVED_GIT1_PLAN.json",
        "received174_original_case": "RECEIVED174_ORIGINAL_CASE.json",
        "before_existing3_provider_union": "PROVIDER_UNION111.json",
        "existing_history3_restorer": "restore_existing_history3.py",
        "existing_history3_restoration_plan": "EXTRA_EXISTING_HISTORY3_PLAN.json",
        "source_review_contract": "source_review_contract.py",
        "full_type_inventory": "FULL_TYPE_INVENTORY.json",
        "base114_provider_union": "PROVIDER_UNION114.json",
        "received_native8_three_restorer": "restore_received_native8_three.py",
        "received_native8_three_restoration_plan": "EXTRA_RECEIVED_NATIVE8_THREE_PLAN.json",
        "received_native8_case_521701": "received-native8-groups/run-52170111601/CASE.json",
        "base117_provider_union": "PROVIDER_UNION117.json",
        "received_width_eleven_restorer": "restore_received_width_eleven.py",
        "received_width_eleven_restoration_plan": "EXTRA_RECEIVED_WIDTH_ELEVEN_PLAN.json",
        "received_width_eleven_case_521893": "received-width-eleven-groups/run-52189351223/CASE.json",
        "base118_provider_union": "PROVIDER_UNION118.json",
        "received_small_fourth_restorer": "restore_received_small_fourth.py",
        "received_small_fourth_restoration_plan": "EXTRA_RECEIVED_SMALL_FOURTH_PLAN.json",
        "received_small_fourth_case_522012": "received-small-fourth-groups/run-52201256345/CASE.json",
        "base119_provider_union": "PROVIDER_UNION119.json",
        "received_native119_three_restorer": "restore_received_native119_three.py",
        "received_native119_three_restoration_plan": "EXTRA_RECEIVED_NATIVE119_THREE_PLAN.json",
        "received_native119_case_522094": "received-native119-groups/run-52209428152/CASE.json",
        "base122_provider_union": "PROVIDER_UNION122.json",
        "received_task16_restorer": "restore_received_task16.py",
        "received_task16_restoration_plan": "EXTRA_RECEIVED_TASK16_PLAN.json",
        "received_task16_case_522298": "received-task16-groups/run-52229843513/CASE.json",
        "base123_provider_union": "PROVIDER_UNION123.json",
        "received_task32_restorer": "restore_received_task32.py",
        "received_task32_restoration_plan": "EXTRA_RECEIVED_TASK32_PLAN.json",
        "received_task32_case_522506": "received-task32-groups/run-52250630316/CASE.json",
        "base124_provider_union": "PROVIDER_UNION124.json",
        "received_task19_task26_restorer": "restore_received_task19_task26.py",
        "received_task19_task26_restoration_plan": "EXTRA_RECEIVED_TASK19_TASK26_PLAN.json",
        "received_task19_task26_case_522899": "received-task19-task26-groups/run-52289908648/CASE.json",
        "task19_task26_transport_exception": "TASK19_TASK26_TRANSPORT_EXCEPTION.json",
        "base126_provider_union": "PROVIDER_UNION126.json",
        "received_fourth_four_three_restorer": "restore_received_fourth_four_three.py",
        "received_fourth_four_three_restoration_plan": "EXTRA_RECEIVED_FOURTH_FOUR_THREE_PLAN.json",
        "received_fourth_four_case_523475": "received-fourth-four-groups/run-52347558013/CASE.json",
        "base129_provider_union": "PROVIDER_UNION129.json",
        "received_upper_fourth_three_restorer": "restore_received_upper_fourth_three.py",
        "received_upper_fourth_three_restoration_plan": "EXTRA_RECEIVED_UPPER_FOURTH_THREE_PLAN.json",
        "received_upper_fourth_case_523627": "received-upper-fourth-groups/run-52362779322/CASE.json",
        "base132_provider_union": "PROVIDER_UNION132.json",
        "received_zero_arm_incoming_restorer": "restore_received_zero_arm_incoming.py",
        "received_zero_arm_incoming_restoration_plan": "EXTRA_RECEIVED_ZERO_ARM_INCOMING_PLAN.json",
        "received_zero_arm_incoming_case_523850": "received-zero-arm-incoming-groups/run-52385031878/CASE.json",
        "base133_provider_union": "PROVIDER_UNION133.json",
        "received_return_frontier_five_restorer": "restore_received_return_frontier_five.py",
        "received_return_frontier_five_restoration_plan": "EXTRA_RECEIVED_RETURN_FRONTIER_FIVE_PLAN.json",
        "received_return_frontier_five_case_524000": "received-return-frontier-five-groups/run-52400079200/CASE.json",
        "base138_provider_union": "PROVIDER_UNION138.json",
        "received_task33_restorer": "restore_received_task33.py",
        "received_task33_restoration_plan": "EXTRA_RECEIVED_TASK33_PLAN.json",
        "received_task33_case_522703": "received-task33-groups/run-52270398887/CASE.json",
        "received_task33_context_subset": "TASK33_CONTEXT_SUBSET.json",
        "base139_provider_union": "PROVIDER_UNION139.json",
        "received_task51_high_family_restorer": "restore_received_task51_high_family.py",
        "received_task51_high_family_restoration_plan": "EXTRA_RECEIVED_TASK51_HIGH_FAMILY_PLAN.json",
        "received_task51_high_family_case_524283": "received-task51-high-family-groups/run-52428315379/CASE.json",
        "base141_provider_union": "PROVIDER_UNION141.json",
        "base147_provider_union": "PROVIDER_UNION147.json",
        "selected_history_seven_restorer": "restore_selected_history_seven.py",
        "selected_history_seven_restoration_plan": "SELECTED_HISTORY_SEVEN_PLAN.json",
        "selected_history_six_restoration_plan": "EXTRA_RECEIVED_SELECTED_HISTORY_SIX_PLAN.json",
        "selected_history_six_case_524494": "received-selected-history-six-groups/run-52449463788/CASE.json"
    }
    for role,name in expected.items():
        item=review[role]
        path=HERE/name
        tracked=str(path.relative_to(ROOT))
        assert item["path"]==tracked
        check(path,item["sha256"],item["bytes"])
        assert git("rev-parse",scope["source_commit"]+":"+tracked).decode().strip()==item["git_blob"]
        assert git("show",scope["source_commit"]+":"+tracked)==path.read_bytes()
    put(EVIDENCE/"controls"/("actual-"+label+"-control-review.json"),raw)
    return review["reviewer"]


def preflight():
    scope=load_scope()
    assert os.environ.get("GITHUB_ACTIONS")=="true"
    assert os.environ.get("GITHUB_REPOSITORY")=="taco-jpg/p196-algorithm"
    assert os.environ.get("GITHUB_EVENT_NAME")=="push"
    assert os.environ.get("GITHUB_REF")=="refs/heads/"+BRANCH
    assert os.environ.get("GITHUB_RUN_ATTEMPT")=="1"
    assert os.environ.get("GITHUB_SHA")==git("rev-parse","HEAD").decode().strip()
    assert "LEAN4CHECKER" not in os.environ
    assert str(HERE.relative_to(ROOT))==SOURCE_PACKET
    reviews=[t["original_source_review"] for t in scope["targets"]]
    control_reviews=[("root",scope["root_control_review"]),("independent",scope["independent_control_review"])]
    commits={scope["source_commit"],scope["activation_base"]}
    commits.update(pin["commit"] for _,pin in control_reviews)
    for commit in sorted(commits):
        assert is_hex(commit,40)
        exists=subprocess.run(["git","-C",str(ROOT),"cat-file","-e",commit+"^{commit}"],
            stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL).returncode==0
        if not exists:
            subprocess.run(["git","-C",str(ROOT),"fetch","--no-tags","--depth=1","origin",commit],check=True)
    base=scope["activation_base"]
    assert git("merge-base","--is-ancestor",base,"HEAD")==b""
    assert git("diff","--exit-code",base,"--","lean","tools")==b""
    assert git("ls-files","--others","--exclude-standard","--","lean","tools")==b""
    for path in CONTROL_PATHS:
        assert git("show",base+":"+path)==(ROOT/path).read_bytes()
    check(ROOT/"tools/verify.py",VERIFIER_SHA)
    check(CLOSURE,CLOSURE_SHA,4268)
    check(HERE/"original_provider.py",PROVIDER_SHA,21943)
    for name,pin in INPUT_PINS.items():
        check(HERE/name,pin["sha256"],pin["bytes"])
    cache=origin_cache()
    record("historical-origin-cache.json",cache.summary())
    binding,received,descriptor_raw=union_module().receiving_ready(HERE)
    assert received["accepted_record"]==json.loads((HERE/"NATIVE_1912_EXPECTED.json").read_text())["accepted_record"]
    assert binding["descriptor_origin"]["bytes"]==len(descriptor_raw)
    allowed_workflows={"research-serotine95-next-history.yml","research-serotine95-metadata.yml"}
    for pattern in ("research-serotine95-*.yml","research-serotine134-*.yml"):
        assert all(p.name in allowed_workflows for p in (ROOT/".github/workflows").glob(pattern))
    assert (ROOT/WORKFLOW).read_bytes()==(HERE/"research-serotine95-next-history.yml.txt").read_bytes()
    paths=git("diff","--name-only",base,"HEAD").decode().splitlines()
    assert all(p.startswith(SOURCE_PACKET+"/") or p==WORKFLOW for p in paths)
    original_scope=json.loads(git("show",scope["source_commit"]+":"+SOURCE_PACKET+"/scope.json"))
    assert {k:v for k,v in original_scope.items() if k not in FREEZE_FIELDS}=={
        k:v for k,v in scope.items() if k not in FREEZE_FIELDS}
    for name in EXECUTABLE_INPUT_FILES:
        path=HERE/name
        assert git("show",scope["source_commit"]+":"+SOURCE_PACKET+"/"+name)==path.read_bytes()
    reviewers=[bind_control_review(pin,scope,label) for label,pin in control_reviews]
    assert len(reviewers)==len(set(reviewers))==2
    project=json.loads(PROJECT.read_text())
    assert project["schema"]=="p196-next-nine-selected-history-project-closure-v1"
    assert project["old_module_count"]==148 and project["new_module_count"]==9
    assert project["new_endpoint_count"]==22 and project["new_native_stages"]==27
    assert project["legacy_module_count"]==6 and project["legacy_graft_count"]==111
    assert project["legacy_modules"]==EXPECTED_LEGACY_MODULES
    provider_union=json.loads((HERE/"PROVIDER_UNION104.json").read_text())
    previous_union=json.loads((HERE/"PROVIDER_UNION94.json").read_text())
    intermediate_union=json.loads((HERE/"PROVIDER_UNION98.json").read_text())
    base_union=json.loads((HERE/"PROVIDER_UNION.json").read_text())
    assert base_union["provider_count"]==91 and base_union["order"]==EXPECTED_BASE_MODULES
    assert previous_union["provider_count"]==94 and previous_union["order"][91:]==EXPECTED_EXTRA_MODULES
    assert previous_union["providers"][:91]==base_union["providers"]
    extra_plan=json.loads((HERE/"EXTRA_PROVIDER_RESTORATION_PLAN.json").read_text())
    assert extra_plan["schema"]=="p196-six-received-git3-restoration-plan-v1"
    assert [p["module"] for p in extra_plan["providers"]]==EXPECTED_EXTRA_MODULES
    assert extra_plan["provider_count_before"]==91 and extra_plan["provider_count_after"]==94
    assert extra_plan["original_endpoint_requests"]==extra_plan["accepted_proof_replays"]==0
    assert previous_union["order"]==EXPECTED_PREVIOUS_MODULES
    assert intermediate_union["provider_count"]==98 and intermediate_union["source_object_files"]==196
    assert intermediate_union["providers"][:94]==previous_union["providers"]
    assert intermediate_union["order"]==EXPECTED_INTERMEDIATE_MODULES
    assert intermediate_union["order"][94:]==EXPECTED_EXISTING_FOUR_MODULES
    assert provider_union["provider_count"]==104 and provider_union["source_object_files"]==208
    assert provider_union["providers"][:94]==previous_union["providers"]
    current_by={row["module"]:row for row in provider_union["providers"]}
    assert len(current_by)==len(provider_union["providers"])==104
    assert all(current_by[row["module"]]==row for row in intermediate_union["providers"])
    assert set(provider_union["order"])==set(EXPECTED_INTERMEDIATE_MODULES+EXPECTED_RECEIVED_SIX_MODULES)
    existing_plan=json.loads((HERE/"EXTRA_EXISTING_GIT4_PLAN.json").read_text())
    assert existing_plan["schema"]=="p196-five104-existing-git4-restoration-plan-v1"
    assert existing_plan["status"]=="VERIFIED_EXISTING_GIT_MEMBERS"
    assert existing_plan["module_order"]==EXPECTED_EXISTING_FOUR_MODULES
    assert existing_plan["provider_count_before"]==94 and existing_plan["provider_count_after"]==98
    assert existing_plan["source_object_files_before"]==188 and existing_plan["source_object_files_after"]==196
    assert existing_plan["base_union_pin"]["sha256"]==digest(HERE/"PROVIDER_UNION94.json")
    assert existing_plan["complete_union_pin"]["sha256"]==digest(HERE/"PROVIDER_UNION98.json")
    received_plan=json.loads((HERE/"EXTRA_RECEIVED_GIT6_PLAN.json").read_text())
    assert received_plan["schema"]=="p196-five104-received-git6-restoration-plan-v1"
    assert received_plan["status"]=="VERIFIED_RECEIVED_MEMBERS"
    assert received_plan["module_order"]==EXPECTED_RECEIVED_SIX_MODULES
    assert received_plan["provider_count_before"]==98 and received_plan["provider_count_after"]==104
    assert received_plan["source_object_files_before"]==196 and received_plan["source_object_files_after"]==208
    assert received_plan["base_union_pin"]["sha256"]==digest(HERE/"PROVIDER_UNION98.json")
    assert received_plan["complete_union_pin"]["sha256"]==digest(HERE/"PROVIDER_UNION104.json")
    assert received_plan["validator_pin"]["sha256"]==digest(HERE/"validate_received_originals.py")
    assert [group["case_id"] for group in received_plan["groups"]]==EXPECTED_RECEIVED_CASES
    assert sum(group["selected_member_count"] for group in received_plan["groups"])==51
    for group in received_plan["groups"]:
        assert group["case_file"]=="received-groups/"+group["case_id"]+"/CASE.json"
        check(HERE/relative(group["case_file"]),group["case_pin"]["sha256"],group["case_pin"]["bytes"])
    for plan in (existing_plan,received_plan):
        assert plan["original_endpoint_requests"]==plan["accepted_proof_replays"]==plan["native_processes"]==plan["ref_mutations"]==0
        assert plan["canonical_keys_created"]==plan["trace_files_created"]==0
    history6_plan=json.loads((HERE/"EXTRA_RECEIVED_HISTORY6_PLAN.json").read_text())
    union110=json.loads((HERE/"PROVIDER_UNION110.json").read_text())
    union111=json.loads((HERE/"PROVIDER_UNION111.json").read_text())
    union114=json.loads((HERE/"PROVIDER_UNION114.json").read_text())
    assert history6_plan["schema"]=="p196-next8-received-history6-restoration-plan-v1"
    assert history6_plan["status"]=="VERIFIED_RECEIVED_MEMBERS"
    assert history6_plan["module_order"]==EXPECTED_HISTORY6_MODULES
    assert history6_plan["provider_count_before"]==104 and history6_plan["provider_count_after"]==110
    assert history6_plan["source_object_files_before"]==208 and history6_plan["source_object_files_after"]==220
    assert history6_plan["base_union_pin"]["sha256"]==digest(HERE/"PROVIDER_UNION104.json")
    assert history6_plan["complete_union_pin"]["sha256"]==digest(HERE/"PROVIDER_UNION110.json")
    assert history6_plan["validator_pin"]["sha256"]==digest(HERE/"validate_received_originals.py")
    assert [group["case_id"] for group in history6_plan["groups"]]==EXPECTED_HISTORY_CASES
    assert sum(group["selected_member_count"] for group in history6_plan["groups"])==48
    for group in history6_plan["groups"]:
        assert group["case_file"]=="received-history-groups/"+group["case_id"]+"/CASE.json"
        check(HERE/relative(group["case_file"]),group["case_pin"]["sha256"],group["case_pin"]["bytes"])
    received174_plan=json.loads((HERE/"EXTRA_RECEIVED_GIT1_PLAN.json").read_text())
    assert received174_plan["schema"]=="p196-five-received-git1-restoration-plan-v1"
    assert received174_plan["status"]=="VERIFIED_RECEIVED_MEMBERS"
    assert received174_plan["module_order"]==EXPECTED_RECEIVED174_MODULES
    assert received174_plan["provider_count_before"]==94 and received174_plan["provider_count_after"]==95
    assert received174_plan["source_object_files_before"]==188 and received174_plan["source_object_files_after"]==190
    assert received174_plan["base_union_pin"]["sha256"]==digest(HERE/"PROVIDER_UNION94.json")
    assert received174_plan["case_pin"]["sha256"]==digest(HERE/"RECEIVED174_ORIGINAL_CASE.json")
    assert received174_plan["validator_pin"]["sha256"]==digest(HERE/"validate_received_originals.py")
    existing3_plan=json.loads((HERE/"EXTRA_EXISTING_HISTORY3_PLAN.json").read_text())
    assert existing3_plan["schema"]=="p196-next8-existing-history3-restoration-plan-v1"
    assert existing3_plan["status"]=="VERIFIED_EXISTING_TRANSPORT_BINDINGS"
    assert existing3_plan["module_order"]==EXPECTED_HISTORY3_MODULES
    assert existing3_plan["provider_count_before"]==111 and existing3_plan["provider_count_after"]==114
    assert existing3_plan["source_object_files_before"]==222 and existing3_plan["source_object_files_after"]==228
    assert existing3_plan["base_union_pin"]["sha256"]==digest(HERE/"PROVIDER_UNION111.json")
    assert existing3_plan["complete_union_pin"]["sha256"]==digest(HERE/"PROVIDER_UNION114.json")
    for plan in (history6_plan,received174_plan,existing3_plan):
        assert plan["original_endpoint_requests"]==plan["accepted_proof_replays"]==plan["native_processes"]==0
        assert plan["canonical_keys_created"]==0
    assert history6_plan["ref_mutations"]==existing3_plan["ref_mutations"]==0
    assert received174_plan["production_intake_performed_by_this_preparation"] is False
    assert history6_plan["trace_files_created"]==received174_plan["trace_files_created"]==existing3_plan["context_trace_files_created"]==0
    assert union110["provider_count"]==110 and union110["source_object_files"]==220
    assert union110["providers"][:104]==provider_union["providers"] and union110["order"]==EXPECTED_UNION110_MODULES
    assert union111["provider_count"]==111 and union111["source_object_files"]==222
    assert union111["providers"][:110]==union110["providers"] and union111["order"]==EXPECTED_UNION111_MODULES
    assert union114["provider_count"]==114 and union114["source_object_files"]==228
    assert union114["providers"][:111]==union111["providers"] and union114["order"]==EXPECTED_UNION114_MODULES
    assert union110["order"][104:]==EXPECTED_HISTORY6_MODULES
    assert union111["order"][110:]==EXPECTED_RECEIVED174_MODULES and union114["order"][111:]==EXPECTED_HISTORY3_MODULES
    native8_plan=json.loads((HERE/"EXTRA_RECEIVED_NATIVE8_THREE_PLAN.json").read_text())
    union117=json.loads((HERE/"PROVIDER_UNION117.json").read_text())
    assert native8_plan["schema"]=="p196-next7-received-native8-three-restoration-plan-v1"
    assert native8_plan["status"]=="VERIFIED_RECEIVED_MEMBERS"
    assert native8_plan["module_order"]==EXPECTED_NATIVE8_THREE_MODULES
    assert native8_plan["provider_count_before"]==114 and native8_plan["provider_count_after"]==117
    assert native8_plan["source_object_files_before"]==228 and native8_plan["source_object_files_added"]==6 and native8_plan["source_object_files_after"]==234
    assert native8_plan["base_union_pin"]["sha256"]==digest(HERE/"PROVIDER_UNION114.json")
    assert native8_plan["complete_union_pin"]["sha256"]==digest(HERE/"PROVIDER_UNION117.json")
    assert native8_plan["validator_pin"]["sha256"]==digest(HERE/"validate_received_originals.py")
    assert [group["case_id"] for group in native8_plan["groups"]]==EXPECTED_NATIVE8_CASES
    assert len(native8_plan["groups"])==1 and native8_plan["groups"][0]["selected_member_count"]==24
    assert native8_plan["original_endpoint_requests"]==native8_plan["accepted_proof_replays"]==native8_plan["native_processes"]==native8_plan["ref_mutations"]==0
    assert native8_plan["canonical_keys_created"]==native8_plan["trace_files_created"]==0
    assert native8_plan["production_intake_performed_by_this_preparation"] is False
    for group in native8_plan["groups"]:
        assert group["case_file"]=="received-native8-groups/"+group["case_id"]+"/CASE.json"
        check(HERE/relative(group["case_file"]),group["case_pin"]["sha256"],group["case_pin"]["bytes"])
    assert union117["provider_count"]==117 and union117["source_object_files"]==234
    assert union117["providers"][:114]==union114["providers"]
    assert union117["order"]==EXPECTED_UNION117_MODULES and union117["order"][114:]==EXPECTED_NATIVE8_THREE_MODULES
    w11_plan=json.loads((HERE/"EXTRA_RECEIVED_WIDTH_ELEVEN_PLAN.json").read_text())
    union118=json.loads((HERE/"PROVIDER_UNION118.json").read_text())
    assert w11_plan["schema"]=="p196-next6-received-width-eleven-restoration-plan-v1"
    assert w11_plan["status"]=="VERIFIED_RECEIVED_MEMBERS"
    assert w11_plan["module_order"]==EXPECTED_WIDTH_ELEVEN_MODULES
    assert w11_plan["provider_count_before"]==117 and w11_plan["provider_count_after"]==118
    assert w11_plan["source_object_files_before"]==234 and w11_plan["source_object_files_added"]==2 and w11_plan["source_object_files_after"]==236
    assert w11_plan["base_union_pin"]["sha256"]==digest(HERE/"PROVIDER_UNION117.json")
    assert w11_plan["complete_union_pin"]["sha256"]==digest(HERE/"PROVIDER_UNION118.json")
    assert w11_plan["validator_pin"]["sha256"]==digest(HERE/"validate_received_originals.py")
    assert [group["case_id"] for group in w11_plan["groups"]]==EXPECTED_WIDTH_ELEVEN_CASES
    assert len(w11_plan["groups"])==1 and w11_plan["groups"][0]["selected_member_count"]==10
    assert w11_plan["original_endpoint_requests"]==w11_plan["accepted_proof_replays"]==w11_plan["native_processes"]==w11_plan["ref_mutations"]==0
    assert w11_plan["canonical_keys_created"]==w11_plan["trace_files_created"]==0
    assert w11_plan["production_intake_performed_by_this_preparation"] is False
    for group in w11_plan["groups"]:
        assert group["case_file"]=="received-width-eleven-groups/"+group["case_id"]+"/CASE.json"
        check(HERE/relative(group["case_file"]),group["case_pin"]["sha256"],group["case_pin"]["bytes"])
    assert scope["received_width_eleven_descriptor"]==w11_plan["groups"][0]["descriptor_origin"]
    assert union118["provider_count"]==118 and union118["source_object_files"]==236
    assert union118["providers"][:117]==union117["providers"]
    assert union118["order"]==EXPECTED_UNION118_MODULES and union118["order"][117:]==EXPECTED_WIDTH_ELEVEN_MODULES
    sf_plan=json.loads((HERE/"EXTRA_RECEIVED_SMALL_FOURTH_PLAN.json").read_text())
    union119=json.loads((HERE/"PROVIDER_UNION119.json").read_text())
    assert sf_plan["schema"]=="p196-next5-received-small-fourth-restoration-plan-v1"
    assert sf_plan["status"]=="VERIFIED_RECEIVED_MEMBERS"
    assert sf_plan["module_order"]==EXPECTED_SMALL_FOURTH_MODULES
    assert sf_plan["provider_count_before"]==118 and sf_plan["provider_count_after"]==119
    assert sf_plan["source_object_files_before"]==236 and sf_plan["source_object_files_added"]==2 and sf_plan["source_object_files_after"]==238
    assert sf_plan["base_union_pin"]["sha256"]==digest(HERE/"PROVIDER_UNION118.json")
    assert sf_plan["complete_union_pin"]["sha256"]==digest(HERE/"PROVIDER_UNION119.json")
    assert sf_plan["validator_pin"]["sha256"]==digest(HERE/"validate_received_originals.py")
    assert [group["case_id"] for group in sf_plan["groups"]]==EXPECTED_SMALL_FOURTH_CASES
    assert len(sf_plan["groups"])==1 and sf_plan["groups"][0]["selected_member_count"]==10
    assert sf_plan["original_endpoint_requests"]==sf_plan["accepted_proof_replays"]==sf_plan["native_processes"]==sf_plan["ref_mutations"]==0
    assert sf_plan["canonical_keys_created"]==sf_plan["trace_files_created"]==0
    assert sf_plan["production_intake_performed_by_this_preparation"] is False
    for group in sf_plan["groups"]:
        assert group["case_file"]=="received-small-fourth-groups/"+group["case_id"]+"/CASE.json"
        check(HERE/relative(group["case_file"]),group["case_pin"]["sha256"],group["case_pin"]["bytes"])
    assert scope["received_small_fourth_descriptor"]==sf_plan["groups"][0]["descriptor_origin"]
    assert union119["provider_count"]==119 and union119["source_object_files"]==238
    assert union119["providers"][:118]==union118["providers"]
    assert union119["order"]==EXPECTED_UNION119_MODULES and union119["order"][118:]==EXPECTED_SMALL_FOURTH_MODULES
    n119_plan=json.loads((HERE/"EXTRA_RECEIVED_NATIVE119_THREE_PLAN.json").read_text())
    union122=json.loads((HERE/"PROVIDER_UNION122.json").read_text())
    assert n119_plan["schema"]=="p196-next2-received-native119-three-restoration-plan-v1"
    assert n119_plan["status"]=="VERIFIED_RECEIVED_MEMBERS"
    assert n119_plan["module_order"]==EXPECTED_NATIVE119_THREE_MODULES
    assert n119_plan["provider_count_before"]==119 and n119_plan["provider_count_after"]==122
    assert n119_plan["source_object_files_before"]==238 and n119_plan["source_object_files_added"]==6 and n119_plan["source_object_files_after"]==244
    assert n119_plan["base_union_pin"]["sha256"]==digest(HERE/"PROVIDER_UNION119.json")
    assert n119_plan["complete_union_pin"]["sha256"]==digest(HERE/"PROVIDER_UNION122.json")
    assert n119_plan["validator_pin"]["sha256"]==digest(HERE/"validate_received_originals.py")
    assert [group["case_id"] for group in n119_plan["groups"]]==EXPECTED_NATIVE119_CASES
    assert len(n119_plan["groups"])==1 and n119_plan["groups"][0]["selected_member_count"]==24
    assert n119_plan["original_endpoint_requests"]==n119_plan["accepted_proof_replays"]==n119_plan["native_processes"]==n119_plan["ref_mutations"]==0
    assert n119_plan["canonical_keys_created"]==n119_plan["trace_files_created"]==0
    assert n119_plan["production_intake_performed_by_this_preparation"] is False
    for group in n119_plan["groups"]:
        assert group["case_file"]=="received-native119-groups/"+group["case_id"]+"/CASE.json"
        check(HERE/relative(group["case_file"]),group["case_pin"]["sha256"],group["case_pin"]["bytes"])
    assert scope["received_native119_three_descriptor"]==n119_plan["groups"][0]["descriptor_origin"]
    assert union122["provider_count"]==122 and union122["source_object_files"]==244
    assert union122["providers"][:119]==union119["providers"]
    assert union122["order"]==EXPECTED_UNION122_MODULES and union122["order"][119:]==EXPECTED_NATIVE119_THREE_MODULES
    provider_union=union122
    t16_plan=json.loads((HERE/"EXTRA_RECEIVED_TASK16_PLAN.json").read_text())
    union123=json.loads((HERE/"PROVIDER_UNION123.json").read_text())
    assert t16_plan["schema"]=="p196-next2-received-task16-restoration-plan-v1"
    assert t16_plan["status"]=="VERIFIED_RECEIVED_MEMBERS"
    assert t16_plan["module_order"]==EXPECTED_TASK16_MODULES
    assert t16_plan["provider_count_before"]==122 and t16_plan["provider_count_after"]==123
    assert t16_plan["source_object_files_before"]==244 and t16_plan["source_object_files_added"]==2 and t16_plan["source_object_files_after"]==246
    assert t16_plan["base_union_pin"]["sha256"]==digest(HERE/"PROVIDER_UNION122.json")
    assert t16_plan["complete_union_pin"]["sha256"]==digest(HERE/"PROVIDER_UNION123.json")
    assert t16_plan["validator_pin"]["sha256"]==digest(HERE/"validate_received_originals.py")
    assert [group["case_id"] for group in t16_plan["groups"]]==EXPECTED_TASK16_CASES
    assert len(t16_plan["groups"])==1 and t16_plan["groups"][0]["selected_member_count"]==10
    assert t16_plan["original_endpoint_requests"]==t16_plan["accepted_proof_replays"]==t16_plan["native_processes"]==t16_plan["ref_mutations"]==0
    assert t16_plan["canonical_keys_created"]==t16_plan["trace_files_created"]==0
    assert t16_plan["production_intake_performed_by_this_preparation"] is False
    for group in t16_plan["groups"]:
        assert group["case_file"]=="received-task16-groups/"+group["case_id"]+"/CASE.json"
        check(HERE/relative(group["case_file"]),group["case_pin"]["sha256"],group["case_pin"]["bytes"])
    assert scope["received_task16_descriptor"]==t16_plan["groups"][0]["descriptor_origin"]
    assert union123["provider_count"]==123 and union123["source_object_files"]==246
    assert union123["providers"][:122]==union122["providers"]
    assert union123["order"]==EXPECTED_UNION123_MODULES and union123["order"][122:]==EXPECTED_TASK16_MODULES
    provider_union=union123
    t32_plan=json.loads((HERE/"EXTRA_RECEIVED_TASK32_PLAN.json").read_text())
    union124=json.loads((HERE/"PROVIDER_UNION124.json").read_text())
    assert t32_plan["schema"]=="p196-next1-received-task32-restoration-plan-v1"
    assert t32_plan["status"]=="VERIFIED_RECEIVED_MEMBERS"
    assert t32_plan["module_order"]==EXPECTED_TASK32_MODULES
    assert t32_plan["provider_count_before"]==123 and t32_plan["provider_count_after"]==124
    assert t32_plan["source_object_files_before"]==246 and t32_plan["source_object_files_added"]==2 and t32_plan["source_object_files_after"]==248
    assert t32_plan["base_union_pin"]["sha256"]==digest(HERE/"PROVIDER_UNION123.json")
    assert t32_plan["complete_union_pin"]["sha256"]==digest(HERE/"PROVIDER_UNION124.json")
    assert t32_plan["validator_pin"]["sha256"]==digest(HERE/"validate_received_originals.py")
    assert [group["case_id"] for group in t32_plan["groups"]]==EXPECTED_TASK32_CASES
    assert len(t32_plan["groups"])==1 and t32_plan["groups"][0]["selected_member_count"]==10
    assert t32_plan["original_endpoint_requests"]==t32_plan["accepted_proof_replays"]==t32_plan["native_processes"]==t32_plan["ref_mutations"]==0
    assert t32_plan["canonical_keys_created"]==t32_plan["trace_files_created"]==0
    assert t32_plan["production_intake_performed_by_this_preparation"] is False
    for group in t32_plan["groups"]:
        assert group["case_file"]=="received-task32-groups/"+group["case_id"]+"/CASE.json"
        check(HERE/relative(group["case_file"]),group["case_pin"]["sha256"],group["case_pin"]["bytes"])
    assert scope["received_task32_descriptor"]==t32_plan["groups"][0]["descriptor_origin"]
    assert union124["provider_count"]==124 and union124["source_object_files"]==248
    assert union124["providers"][:123]==union123["providers"]
    assert union124["order"]==EXPECTED_UNION124_MODULES and union124["order"][123:]==EXPECTED_TASK32_MODULES
    provider_union=union124
    t1926_plan=json.loads((HERE/"EXTRA_RECEIVED_TASK19_TASK26_PLAN.json").read_text())
    union126=json.loads((HERE/"PROVIDER_UNION126.json").read_text())
    assert t1926_plan["schema"]=="p196-next1-received-task19-task26-restoration-plan-v1"
    assert t1926_plan["status"]=="VERIFIED_RECEIVED_MEMBERS"
    assert t1926_plan["module_order"]==EXPECTED_TASK19_TASK26_MODULES
    assert t1926_plan["provider_count_before"]==124 and t1926_plan["provider_count_after"]==126
    assert t1926_plan["source_object_files_before"]==248 and t1926_plan["source_object_files_added"]==4 and t1926_plan["source_object_files_after"]==252
    assert t1926_plan["base_union_pin"]["sha256"]==digest(HERE/"PROVIDER_UNION124.json")
    assert t1926_plan["complete_union_pin"]["sha256"]==digest(HERE/"PROVIDER_UNION126.json")
    assert t1926_plan["validator_pin"]["sha256"]==digest(HERE/"validate_received_originals.py")
    assert [group["case_id"] for group in t1926_plan["groups"]]==EXPECTED_TASK19_TASK26_CASES
    assert len(t1926_plan["groups"])==1 and t1926_plan["groups"][0]["selected_member_count"]==17
    assert t1926_plan["original_endpoint_requests"]==t1926_plan["accepted_proof_replays"]==t1926_plan["native_processes"]==t1926_plan["ref_mutations"]==0
    assert t1926_plan["canonical_keys_created"]==t1926_plan["trace_files_created"]==0
    assert t1926_plan["production_intake_performed_by_this_preparation"] is False
    for group in t1926_plan["groups"]:
        assert group["case_file"]=="received-task19-task26-groups/"+group["case_id"]+"/CASE.json"
        check(HERE/relative(group["case_file"]),group["case_pin"]["sha256"],group["case_pin"]["bytes"])
    assert scope["received_task19_task26_descriptor"]==t1926_plan["groups"][0]["descriptor_origin"]
    assert t1926_plan["transport_exception_file"]=="TASK19_TASK26_TRANSPORT_EXCEPTION.json"
    assert t1926_plan["transport_exception_pin"]==INPUT_PINS["TASK19_TASK26_TRANSPORT_EXCEPTION.json"]
    assert union126["provider_count"]==126 and union126["source_object_files"]==252
    assert union126["providers"][:124]==union124["providers"]
    assert union126["order"]==EXPECTED_UNION126_MODULES and union126["order"][124:]==EXPECTED_TASK19_TASK26_MODULES
    f4_plan=json.loads((HERE/"EXTRA_RECEIVED_FOURTH_FOUR_THREE_PLAN.json").read_text())
    union129=json.loads((HERE/"PROVIDER_UNION129.json").read_text())
    assert f4_plan["schema"]=="p196-next3-received-fourth-four-three-restoration-plan-v1"
    assert f4_plan["status"]=="VERIFIED_RECEIVED_MEMBERS"
    assert f4_plan["module_order"]==EXPECTED_FOURTH_FOUR_THREE_MODULES
    assert f4_plan["provider_count_before"]==126 and f4_plan["provider_count_after"]==129
    assert f4_plan["source_object_files_before"]==252 and f4_plan["source_object_files_added"]==6 and f4_plan["source_object_files_after"]==258
    assert f4_plan["base_union_pin"]==INPUT_PINS["PROVIDER_UNION126.json"]
    assert f4_plan["complete_union_pin"]==INPUT_PINS["PROVIDER_UNION129.json"]
    assert f4_plan["validator_pin"]==INPUT_PINS["validate_received_originals.py"]
    assert [group["case_id"] for group in f4_plan["groups"]]==EXPECTED_FOURTH_FOUR_THREE_CASES
    assert len(f4_plan["groups"])==1 and f4_plan["groups"][0]["selected_member_count"]==24
    assert f4_plan["original_endpoint_requests"]==f4_plan["accepted_proof_replays"]==f4_plan["native_processes"]==f4_plan["ref_mutations"]==0
    assert f4_plan["canonical_keys_created"]==f4_plan["trace_files_created"]==0
    assert f4_plan["production_intake_performed_by_this_preparation"] is False
    for group in f4_plan["groups"]:
        assert group["case_file"]=="received-fourth-four-groups/"+group["case_id"]+"/CASE.json"
        check(HERE/relative(group["case_file"]),group["case_pin"]["sha256"],group["case_pin"]["bytes"])
    assert scope["received_fourth_four_three_descriptor"]==f4_plan["groups"][0]["descriptor_origin"]
    assert union129["provider_count"]==union129["ready_provider_count"]==129
    assert union129["source_object_files"]==union129["ready_source_object_files"]==258
    assert union129["root_custody_admission_confirmed"] is True
    assert union129["providers"][:126]==union126["providers"]
    assert union129["order"]==EXPECTED_UNION129_MODULES and union129["order"][126:]==EXPECTED_FOURTH_FOUR_THREE_MODULES
    provider_union=union129
    uf_plan=json.loads((HERE/"EXTRA_RECEIVED_UPPER_FOURTH_THREE_PLAN.json").read_text())
    union132=json.loads((HERE/"PROVIDER_UNION132.json").read_text())
    assert uf_plan["schema"]=="p196-next-return-received-upper-fourth-three-restoration-plan-v1"
    assert uf_plan["status"]=="VERIFIED_RECEIVED_MEMBERS"
    assert uf_plan["module_order"]==EXPECTED_UPPER_FOURTH_THREE_MODULES
    assert uf_plan["provider_count_before"]==129 and uf_plan["provider_count_after"]==132
    assert uf_plan["source_object_files_before"]==258 and uf_plan["source_object_files_added"]==6 and uf_plan["source_object_files_after"]==264
    assert uf_plan["base_union_pin"]==INPUT_PINS["PROVIDER_UNION129.json"]
    assert uf_plan["complete_union_pin"]==INPUT_PINS["PROVIDER_UNION132.json"]
    assert uf_plan["validator_pin"]==INPUT_PINS["validate_received_originals.py"]
    assert [group["case_id"] for group in uf_plan["groups"]]==EXPECTED_UPPER_FOURTH_THREE_CASES
    assert len(uf_plan["groups"])==1 and uf_plan["groups"][0]["selected_member_count"]==24
    assert uf_plan["original_endpoint_requests"]==uf_plan["accepted_proof_replays"]==uf_plan["native_processes"]==uf_plan["ref_mutations"]==0
    assert uf_plan["canonical_keys_created"]==uf_plan["trace_files_created"]==0
    assert uf_plan["production_intake_performed_by_this_preparation"] is False
    for group in uf_plan["groups"]:
        assert group["case_file"]=="received-upper-fourth-groups/"+group["case_id"]+"/CASE.json"
        check(HERE/relative(group["case_file"]),group["case_pin"]["sha256"],group["case_pin"]["bytes"])
    assert scope["received_upper_fourth_three_descriptor"]==uf_plan["groups"][0]["descriptor_origin"]
    assert union132["provider_count"]==union132["ready_provider_count"]==132
    assert union132["source_object_files"]==union132["ready_source_object_files"]==264
    assert union132["root_custody_admission_confirmed"] is True
    assert union132["providers"][:129]==union129["providers"]
    assert union132["order"]==EXPECTED_UNION132_MODULES and union132["order"][129:]==EXPECTED_UPPER_FOURTH_THREE_MODULES
    provider_union=union132
    zi_plan=json.loads((HERE/"EXTRA_RECEIVED_ZERO_ARM_INCOMING_PLAN.json").read_text())
    union133=json.loads((HERE/"PROVIDER_UNION133.json").read_text())
    assert zi_plan["schema"]=="p196-next-return-received-zero-arm-incoming-restoration-plan-v1"
    assert zi_plan["status"]=="VERIFIED_RECEIVED_MEMBERS"
    assert zi_plan["module_order"]==EXPECTED_ZERO_ARM_INCOMING_MODULES
    assert zi_plan["provider_count_before"]==132 and zi_plan["provider_count_after"]==133
    assert zi_plan["source_object_files_before"]==264 and zi_plan["source_object_files_added"]==2 and zi_plan["source_object_files_after"]==266
    assert zi_plan["base_union_pin"]==INPUT_PINS["PROVIDER_UNION132.json"]
    assert zi_plan["complete_union_pin"]==INPUT_PINS["PROVIDER_UNION133.json"]
    assert zi_plan["validator_pin"]==INPUT_PINS["validate_received_originals.py"]
    assert [group["case_id"] for group in zi_plan["groups"]]==EXPECTED_ZERO_ARM_INCOMING_CASES
    assert len(zi_plan["groups"])==1 and zi_plan["groups"][0]["selected_member_count"]==10
    assert zi_plan["original_endpoint_requests"]==zi_plan["accepted_proof_replays"]==zi_plan["native_processes"]==zi_plan["ref_mutations"]==0
    assert zi_plan["canonical_keys_created"]==zi_plan["trace_files_created"]==0
    assert zi_plan["production_intake_performed_by_this_preparation"] is False
    for group in zi_plan["groups"]:
        assert group["case_file"]=="received-zero-arm-incoming-groups/"+group["case_id"]+"/CASE.json"
        check(HERE/relative(group["case_file"]),group["case_pin"]["sha256"],group["case_pin"]["bytes"])
    assert scope["received_zero_arm_incoming_descriptor"]==zi_plan["groups"][0]["descriptor_origin"]
    assert union133["provider_count"]==union133["ready_provider_count"]==133
    assert union133["source_object_files"]==union133["ready_source_object_files"]==266
    assert union133["root_custody_admission_confirmed"] is True
    assert union133["providers"][:132]==union132["providers"]
    assert union133["order"]==EXPECTED_UNION133_MODULES and union133["order"][132:]==EXPECTED_ZERO_ARM_INCOMING_MODULES
    provider_union=union133
    rf5_plan=json.loads((HERE/"EXTRA_RECEIVED_RETURN_FRONTIER_FIVE_PLAN.json").read_text())
    union138=json.loads((HERE/"PROVIDER_UNION138.json").read_text())
    assert rf5_plan["schema"]=="p196-next-return-received-return-frontier-five-restoration-plan-v1"
    assert rf5_plan["status"]=="VERIFIED_RECEIVED_MEMBERS"
    assert rf5_plan["module_order"]==EXPECTED_RETURN_FRONTIER_FIVE_MODULES
    assert rf5_plan["provider_count_before"]==133 and rf5_plan["provider_count_after"]==138
    assert rf5_plan["source_object_files_before"]==266 and rf5_plan["source_object_files_added"]==10 and rf5_plan["source_object_files_after"]==276
    assert rf5_plan["base_union_pin"]==INPUT_PINS["PROVIDER_UNION133.json"]
    assert rf5_plan["complete_union_pin"]==INPUT_PINS["PROVIDER_UNION138.json"]
    assert rf5_plan["validator_pin"]==INPUT_PINS["validate_received_originals.py"]
    assert [group["case_id"] for group in rf5_plan["groups"]]==EXPECTED_RETURN_FRONTIER_FIVE_CASES
    assert len(rf5_plan["groups"])==1 and rf5_plan["groups"][0]["selected_member_count"]==38
    assert rf5_plan["original_endpoint_requests"]==rf5_plan["accepted_proof_replays"]==rf5_plan["native_processes"]==rf5_plan["ref_mutations"]==0
    assert rf5_plan["canonical_keys_created"]==rf5_plan["trace_files_created"]==0
    assert rf5_plan["production_intake_performed_by_this_preparation"] is False
    for group in rf5_plan["groups"]:
        assert group["case_file"]=="received-return-frontier-five-groups/"+group["case_id"]+"/CASE.json"
        check(HERE/relative(group["case_file"]),group["case_pin"]["sha256"],group["case_pin"]["bytes"])
    assert scope["received_return_frontier_five_descriptor"]==rf5_plan["groups"][0]["descriptor_origin"]
    assert union138["provider_count"]==union138["ready_provider_count"]==138
    assert union138["source_object_files"]==union138["ready_source_object_files"]==276
    assert union138["root_custody_admission_confirmed"] is True
    assert union138["providers"][:133]==union133["providers"]
    assert union138["order"]==EXPECTED_UNION138_MODULES and union138["order"][133:]==EXPECTED_RETURN_FRONTIER_FIVE_MODULES
    provider_union=union138
    t33_plan=json.loads((HERE/"EXTRA_RECEIVED_TASK33_PLAN.json").read_text())
    union139=json.loads((HERE/"PROVIDER_UNION139.json").read_text())
    assert t33_plan["schema"]=="p196-next-return-received-task33-restoration-plan-v1"
    assert t33_plan["status"]=="VERIFIED_RECEIVED_MEMBERS"
    assert t33_plan["module_order"]==EXPECTED_TASK33_MODULES
    assert t33_plan["provider_count_before"]==138 and t33_plan["provider_count_after"]==139
    assert t33_plan["source_object_files_before"]==276 and t33_plan["source_object_files_added"]==2 and t33_plan["source_object_files_after"]==278
    assert t33_plan["base_union_pin"]==INPUT_PINS["PROVIDER_UNION138.json"]
    assert t33_plan["complete_union_pin"]==INPUT_PINS["PROVIDER_UNION139.json"]
    assert t33_plan["validator_pin"]==INPUT_PINS["validate_received_originals.py"]
    assert [group["case_id"] for group in t33_plan["groups"]]==EXPECTED_TASK33_CASES
    assert len(t33_plan["groups"])==1 and t33_plan["groups"][0]["selected_member_count"]==10
    assert t33_plan["original_endpoint_requests"]==t33_plan["accepted_proof_replays"]==t33_plan["native_processes"]==t33_plan["ref_mutations"]==0
    assert t33_plan["canonical_keys_created"]==t33_plan["trace_files_created"]==0
    assert t33_plan["production_intake_performed_by_this_preparation"] is False
    for group in t33_plan["groups"]:
        assert group["case_file"]=="received-task33-groups/"+group["case_id"]+"/CASE.json"
        check(HERE/relative(group["case_file"]),group["case_pin"]["sha256"],group["case_pin"]["bytes"])
    assert scope["received_task33_descriptor"]==t33_plan["groups"][0]["descriptor_origin"]
    assert union139["provider_count"]==union139["ready_provider_count"]==139
    assert union139["source_object_files"]==union139["ready_source_object_files"]==278
    assert union139["historical_root_custody_admission_confirmed"] is True
    assert union139["providers"][:138]==union138["providers"]
    assert union139["order"]==EXPECTED_UNION139_MODULES and union139["order"][138:]==EXPECTED_TASK33_MODULES
    provider_union=union139
    subset=json.loads((HERE/"TASK33_CONTEXT_SUBSET.json").read_text())
    assert subset["status"]=="EXACT_124_PAIR_SUBSET_OF_SELECTED138"
    assert subset["historical_context_provider_count"]==subset["matched_pairs"]==len(subset["rows"])==124
    assert subset["selected_base_provider_count"]==138 and subset["descriptor_origin"]==scope["received_task33_descriptor"]
    by138={row["module"]:row for row in union138["providers"]}
    assert len({row["module"] for row in subset["rows"]})==124
    for row in subset["rows"]:
        assert row["historical"]==row["selected138"]=={role:{k:by138[row["module"]][role][k] for k in ("bytes","sha256")} for role in ("source","object")}
    pair_plan=json.loads((HERE/"EXTRA_RECEIVED_TASK51_HIGH_FAMILY_PLAN.json").read_text())
    union141=json.loads((HERE/"PROVIDER_UNION141.json").read_text())
    assert pair_plan["schema"]=="p196-next-return-received-task51-high-family-restoration-plan-v1"
    assert pair_plan["status"]=="VERIFIED_RECEIVED_MEMBERS"
    assert pair_plan["module_order"]==EXPECTED_TASK51_HIGH_FAMILY_MODULES
    assert pair_plan["provider_count_before"]==139 and pair_plan["provider_count_after"]==141
    assert pair_plan["extra_provider_count"]==2
    assert pair_plan["source_object_files_before"]==278 and pair_plan["source_object_files_added"]==4 and pair_plan["source_object_files_after"]==282
    assert pair_plan["base_union_pin"]==INPUT_PINS["PROVIDER_UNION139.json"]
    assert pair_plan["complete_union_pin"]==INPUT_PINS["PROVIDER_UNION141.json"]
    assert pair_plan["validator_pin"]==INPUT_PINS["validate_received_originals.py"]
    assert [group["case_id"] for group in pair_plan["groups"]]==EXPECTED_TASK51_HIGH_FAMILY_CASES
    assert len(pair_plan["groups"])==1 and pair_plan["groups"][0]["selected_member_count"]==17
    assert pair_plan["original_endpoint_requests"]==pair_plan["accepted_proof_replays"]==pair_plan["native_processes"]==pair_plan["ref_mutations"]==0
    assert pair_plan["canonical_keys_created"]==pair_plan["trace_files_created"]==0
    assert pair_plan["production_intake_performed_by_this_preparation"] is False
    assert scope["received_task51_high_family_descriptor"]==pair_plan["groups"][0]["descriptor_origin"]
    assert union141["provider_count"]==union141["ready_provider_count"]==141
    assert union141["source_object_files"]==union141["ready_source_object_files"]==282
    assert union141["historical_root_custody_admission_confirmed"] is True
    assert union141["providers"][:139]==union139["providers"]
    assert union141["order"]==EXPECTED_UNION141_MODULES and union141["order"][139:]==EXPECTED_TASK51_HIGH_FAMILY_MODULES
    by139={row["module"]:row for row in union139["providers"]}
    for group in pair_plan["groups"]:
        assert group["case_file"]=="received-task51-high-family-groups/"+group["case_id"]+"/CASE.json"
        check(HERE/relative(group["case_file"]),group["case_pin"]["sha256"],group["case_pin"]["bytes"])
        pair_case=json.loads((HERE/relative(group["case_file"])).read_text())
        assert group["historical_context_provider_count"]==pair_case["original_old_module_count"]==139
        assert group["original"]==pair_case["original"] and group["original_partition"]==pair_case["original_partition"]
        assert [row["module"] for row in pair_case["providers"]]==EXPECTED_TASK51_HIGH_FAMILY_MODULES
        assert pair_case["selected_member_count"]==group["selected_member_count"]==17
        assert pair_case["expected_old_objects"]=={m:{k:by139[m]["object"][k] for k in ("bytes","sha256")} for m in EXPECTED_UNION139_MODULES}
    union147=json.loads((HERE/"PROVIDER_UNION147.json").read_text())
    union148=json.loads((HERE/"PROVIDER_UNION148.json").read_text())
    seven_plan=json.loads((HERE/"SELECTED_HISTORY_SEVEN_PLAN.json").read_text())
    assert seven_plan["schema"]=="p196-selected-history-seven-restoration-plan-v1"
    assert seven_plan["status"]=="READY_ACCEPTED_GIT_ONLY"
    assert seven_plan["base_provider_count"]==141 and seven_plan["provider_count"]==148
    assert seven_plan["received_six_count"]==6 and seven_plan["local_native_count"]==1
    assert seven_plan["source_object_files_added"]==14 and seven_plan["source_object_files_after"]==296
    assert seven_plan["base_union_pin"]==INPUT_PINS["PROVIDER_UNION141.json"]
    assert seven_plan["six_union_pin"]==INPUT_PINS["PROVIDER_UNION147.json"]
    assert seven_plan["complete_union_pin"]==INPUT_PINS["PROVIDER_UNION148.json"]
    assert seven_plan["six_plan_pin"]==INPUT_PINS["EXTRA_RECEIVED_SELECTED_HISTORY_SIX_PLAN.json"]
    assert seven_plan["module_order"]==EXPECTED_SELECTED_HISTORY_SEVEN_MODULES
    assert union147["providers"][:141]==union141["providers"]
    assert union148["providers"][:147]==union147["providers"]
    assert union147["provider_count"]==147 and union148["provider_count"]==148
    assert union148["source_object_files"]==296
    assert union147["status"]==union148["status"]=="ROOT_CUSTODY_CONFIRMED"
    assert union148["root_custody_admission_confirmed"] is True
    assert union148["order"]==EXPECTED_OLD_MODULES
    assert union148["order"][141:]==EXPECTED_SELECTED_HISTORY_SEVEN_MODULES
    assert union148["providers"][-1]==seven_plan["thirteen"]["provider"]
    assert union148["providers"][-1]["acceptance_kind"]=="ORIGINAL_LOCAL_NATIVE_ACCEPTANCE_GIT"
    assert union148["providers"][-1]["acceptance"]["record"]["status"]=="COMPILE_REPLAY_AUDIT_PASS"
    for key in ("original_endpoint_requests","archive_requests","native_processes","accepted_proof_replays","ref_mutations","canonical_keys_created"):
        assert seven_plan[key]==0
    provider_union=union148
    assert set(EXPECTED_MODULES).isdisjoint(EXPECTED_OLD_MODULES)
    assert provider_union["order"]==EXPECTED_OLD_MODULES
    assert [node["module"] for node in provider_union["providers"]]==EXPECTED_OLD_MODULES
    assert project["old_modules"]==[
        {k:node[k] for k in ("module","imports","source","object","restoration","accepted_key","acceptance_kind")}
        for node in provider_union["providers"]]
    assert project["project_order"]==EXPECTED_OLD_MODULES+EXPECTED_MODULES
    assert [x["module"] for x in project["old_modules"]]==EXPECTED_OLD_MODULES
    assert project["new_modules"]==[
        {k:t[k] for k in ("module","imports","endpoints")} for t in scope["targets"]]
    assert project["unselected_dependencies"]==[] and project["native_reexecution_of_old"]==0
    seen=set()
    for node in project["old_modules"]+project["new_modules"]:
        deps=[n for n in node["imports"] if n.startswith("P196.")]
        assert project["project_edges"][node["module"]]==deps
        assert set(deps)<=seen
        seen.add(node["module"])
    assert seen==set(EXPECTED_OLD_MODULES+EXPECTED_MODULES)
    bindings=json.loads((HERE/"ORIGINAL_GIT_BINDINGS.json").read_text())
    assert bindings["schema"]=="p196-r95-affine-nine-consumers-original-git-bindings-v1"
    assert bindings["original_payload_downloads"]==0 and len(bindings["grafts"])==111
    for item in bindings["grafts"]:
        path=HERE/relative(item["path"])
        assert path.is_file() and path.stat().st_size==item["bytes"]
        assert git("rev-parse","HEAD:"+str(path.relative_to(ROOT))).decode().strip()==item["git_blob"]
        if item["sha256"] is not None:
            check(path,item["sha256"],item["bytes"])
    schemas=json.loads((HERE/"SOURCE_REVIEW_SCHEMA_ALLOWLIST.json").read_text())
    assert schemas["schema"]=="p196-next-six-source-review-schema-allowlist-v1"
    assert schemas["allowed"]==["p196-independent-source-api-review-v1"]
    assert set(schemas["per_module"])==set(EXPECTED_MODULES)
    assert schemas["per_module"]=={t["module"]:t["source_review_schema"] for t in scope["targets"]}
    assert all(s in schemas["allowed"] for s in schemas["per_module"].values())
    assert set(schemas["representation_per_module"])==set(schemas["explicit_imported_types_representation_per_module"])==set(EXPECTED_MODULES)
    assert set(schemas["reviewed_snapshot_commit_per_module"])==set(EXPECTED_MODULES)
    review_contract_path=HERE/"source_review_contract.py"
    check(review_contract_path,INPUT_PINS["source_review_contract.py"]["sha256"],INPUT_PINS["source_review_contract.py"]["bytes"])
    review_spec=importlib.util.spec_from_file_location("r95_next7_source_review_contract",review_contract_path)
    source_review_contract=importlib.util.module_from_spec(review_spec)
    review_spec.loader.exec_module(source_review_contract)
    full_inventory=json.loads((HERE/"FULL_TYPE_INVENTORY.json").read_text())
    assert full_inventory["new_module_count"]==9 and full_inventory["new_endpoint_count"]==22
    assert [row["module"] for row in full_inventory["modules"]]==EXPECTED_MODULES
    for index,target in enumerate(scope["targets"]):
        for role in ("source","audit"):
            path=ROOT/relative(target[role+"_path"])
            check(path,target[role+"_sha256"],target[role+"_bytes"])
            origin={"commit":target[role+"_origin_commit"],"path":str(relative(target[role+"_origin_path"])),
                "bytes":target[role+"_bytes"],"sha256":target[role+"_sha256"],"git_blob":target[role+"_git_blob"]}
            assert cache.read(origin,target[role+"_bytes"])==path.read_bytes()
        snapshots=target["review_snapshot_files"]
        if target["review_snapshot_commit"] not in (None,target["source_origin_commit"]):
            assert target["review_snapshot_commit"]==target["source_author_final"]
            assert set(snapshots)=={"source","audit"}
        else:
            assert snapshots=={}
        for role,origin in snapshots.items():
            assert origin["commit"]==target["review_snapshot_commit"]
            assert origin["path"]==target[role+"_origin_path"]
            assert {key:origin[key] for key in ("bytes","sha256","git_blob")}=={
                key:target[role+"_"+key] for key in ("bytes","sha256","git_blob")}
            assert cache.read(origin,target[role+"_bytes"])==(ROOT/target[role+"_path"]).read_bytes()
        body=(ROOT/target["source_path"]).read_text()
        audit=(ROOT/target["audit_path"]).read_text()
        assert [s.strip()[7:] for s in body.splitlines() if s.strip().startswith("import ")]==target["imports"]
        assert [s.strip()[7:] for s in audit.splitlines() if s.strip().startswith("import ")]==[target["module"]]
        assert re.findall(r"(?m)^#print axioms (.+)$",body)==target["source_axiom_commands"]
        assert re.findall(r"(?m)^#print axioms (.+)$",audit)==target["audit_axiom_commands"]
        assert target["audit_axiom_commands"]==target["endpoints"]
        assert target["source_axiom_namespace"]==target["module"]
        assert re.findall(r"(?m)^namespace (.+)$",body)==[target["module"]]
        assert re.findall(r"(?m)^end (.+)$",body)==[target["module"]]
        namespace_start=body.index("namespace "+target["module"]+"\n")
        namespace_end=body.rindex("end "+target["module"])
        commands=list(re.finditer(r"(?m)^#print axioms (.+)$",body))
        assert len(commands)==len(target["endpoints"])
        resolved=[]
        for match in commands:
            command=match.group(1)
            if command in target["endpoints"]:
                resolved.append(command)
            else:
                assert re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*",command)
                assert namespace_start < match.start() < namespace_end
                resolved.append(target["module"]+"."+command)
        assert resolved==target["source_axiom_resolved_endpoints"]==target["endpoints"]
        assert len(re.findall(r"(?m)^example\b",audit))==target["explicit_imported_types"]==len(target["endpoints"])
        reviewed=json.loads(review_bytes(target["original_source_review"],historical=True))
        assert 0<=index<len(EXPECTED_MODULES)==9
        current_review=source_review_contract.validate(reviewed,target,body,audit,schemas)
        inventory_row=full_inventory["modules"][index]
        assert inventory_row["endpoints"]==target["endpoints"]
        assert current_review["full_public_types"]==inventory_row["full_public_types"]
        assert current_review["full_expanded_types"]==inventory_row["full_expanded_types"]
    for name in CONTROL_FILES:
        put(EVIDENCE/"controls"/name,(HERE/name).read_bytes())
    record("preflight.json",{"status":"PASS","head":git("rev-parse","HEAD").decode().strip(),
        "base":base,"scope_sha256":digest(SCOPE),"intake_sha256":digest(INTAKE),
        "closure_sha256":digest(CLOSURE),"project_closure_sha256":digest(PROJECT),
        "canonical_verifier_sha256":digest(ROOT/"tools/verify.py"),
        "mode":"standalone","canonical_verifier_invoked":False,"changed_paths":paths,
        "original_source_reviews":reviews,"control_reviews":[{"role":label,**pin} for label,pin in control_reviews],
        "new_modules":EXPECTED_MODULES,"new_endpoints":EXPECTED_ENDPOINTS,
        "old_modules":EXPECTED_OLD_MODULES,"source_audit_edits":0,
        "provider_union_count":148,"base_provider_union_count":91,"existing_git_provider_count":3,"existing_git4_provider_count":4,"received_git6_provider_count":6,
            "received_history6_provider_count":6,"received174_provider_count":1,"existing_history3_provider_count":3,
            "received_native8_three_provider_count":3,"received_width_eleven_provider_count":1,"received_small_fourth_provider_count":1,"received_native119_three_provider_count":3,"received_task16_provider_count":1,"received_task32_provider_count":1,"received_task19_task26_provider_count":2,"received_fourth_four_three_provider_count":3,"received_upper_fourth_three_provider_count":3,"received_zero_arm_incoming_provider_count":1,"received_return_frontier_five_provider_count":5,"received_task33_provider_count":1,"received_task51_high_family_provider_count":2,
        "legacy_module_count":6,"legacy_graft_count":111,
        "received1912_descriptor_origin":binding["descriptor_origin"],"receiver_original_requests":0})
    return scope



def provider_module():
    check(HERE/"original_provider.py",PROVIDER_SHA,21943)
    spec=importlib.util.spec_from_file_location("r11_original_provider",HERE/"original_provider.py")
    module=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def union_module():
    path=HERE/"restore_union91.py"
    check(path,INPUT_PINS["restore_union91.py"]["sha256"],INPUT_PINS["restore_union91.py"]["bytes"])
    spec=importlib.util.spec_from_file_location("r134_union91_restore",path)
    module=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    module.ORIGIN_CACHE=origin_cache()
    return module


def restore_original_imports(closure,intake):
    assert closure["project_module_count"]==2
    assert closure["project_order"]==[FOUNDATION,PREFIX]
    assert [m["module"] for m in closure["modules"]]==[FOUNDATION,PREFIX]
    old={m["module"]:m for m in closure["modules"]}
    assert old[FOUNDATION]["imports"]==["Std"] and old[PREFIX]["imports"]==[FOUNDATION]
    spec=intake["archive"]
    archive=HERE/relative(spec["file"])
    check(archive,spec["sha256"],spec["bytes"])
    assert git("rev-parse","HEAD:"+str(archive.relative_to(ROOT))).decode().strip()==spec["git_blob"]
    manifest_path=HERE/relative(spec["manifest_file"])
    check(manifest_path,spec["manifest_sha256"],spec["manifest_bytes"])
    assert git("rev-parse","HEAD:"+str(manifest_path.relative_to(ROOT))).decode().strip()==spec["manifest_git_blob"]
    pins=json.loads(manifest_path.read_text())
    assert len(pins)==spec["original_pinned_members"]==66
    bodies={}
    with tarfile.open(archive,"r:gz") as tar:
        names=tar.getnames()
        assert len(names)==len(set(names))
        for name,pin in pins.items():
            relative(name)
            member=tar.getmember(name)
            assert member.isfile()
            data=tar.extractfile(member).read()
            assert len(data)==pin["bytes"] and sha(data)==pin["sha256"],name
            bodies[name]=data
    accepted=json.loads(bodies["acceptance.json"])
    dep=json.loads(bodies["dependency-acceptance.json"])
    report=json.loads(bodies["verification.json"])
    assert accepted["status"]==report["status"]=="passed"
    assert accepted["source_commit"]==report["source_commit"]==spec["source_commit"]
    assert report["toolchain"]=="leanprover/lean4:v4.19.0"
    assert accepted["prefix_key"]==dep["prefix_key"]==old[PREFIX]["original_accepted_key"]
    assert accepted["foundation_key"]==old[FOUNDATION]["original_accepted_key"]
    assert dep["status"]=="freshly-checked-regeneration"
    assert dep["new_mathematical_credit"]==0 and dep["ledger_manually_changed"] is False
    assert all(set(v)<=ALLOWED for v in dep["observed_axioms"].values())
    for role in ("source","object","trace"):
        assert dep[role+"_sha256"]==old[PREFIX][role+"_sha256"]
    receipt_spec=intake["foundation_acceptance"]
    receipt_path=HERE/relative(receipt_spec["file"])
    check(receipt_path,receipt_spec["sha256"],receipt_spec["bytes"])
    assert git("rev-parse","HEAD:"+str(receipt_path.relative_to(ROOT))).decode().strip()==receipt_spec["git_blob"]
    foundation_record=json.loads(receipt_path.read_text())
    assert foundation_record["status"]=="EXACT_ACCEPTED_DEPENDENCY_RESTORATION_ONLY"
    assert foundation_record["toolchain"]=="leanprover/lean4:v4.19.0"
    assert foundation_record["new_compilation_performed"] is False
    assert foundation_record["new_kernel_replay_performed"] is False
    entry=receipt_spec["expected_entry"]
    assert contains_node(foundation_record,entry)
    assert entry["module"]==FOUNDATION
    assert entry["accepted_kernel_key"]==old[FOUNDATION]["original_accepted_key"]
    for item in [old[FOUNDATION]]:
        module=item["module"]
        for role,suffix in (("source",".lean"),("object",".olean")):
            data=bodies[item[role+"_member"]]
            assert len(data)==item[role+"_bytes"] and sha(data)==item[role+"_sha256"]
            dest=CONTEXT/module_path(module,suffix)
            put(dest,data);dest.chmod(0o444)
        source=bodies[item["source_member"]].decode()
        assert [line.strip()[7:] for line in source.splitlines() if line.strip().startswith("import ")]==item["imports"]
        trace=bodies[item["trace_member"]]
        assert len(trace)==item["trace_bytes"] and sha(trace)==item["trace_sha256"]
        assert sha(b"leanprover/lean4:v4.19.0"+bodies[item["object_member"]]+trace)==item["original_accepted_key"]
        put(EVIDENCE/"original-import-traces"/(module+".trace"),trace)
    foundation_item=old[FOUNDATION]
    for role,suffix in (("source",".lean"),("object",".olean"),("trace",".trace")):
        expected={"bytes":foundation_item[role+"_bytes"],"sha256":foundation_item[role+"_sha256"]}
        entry_pin=next(v for v in entry["files"] if v["path"]=="lean/"+str(module_path(FOUNDATION,suffix)))
        assert {k:entry_pin[k] for k in expected}==expected
    put(EVIDENCE/"original-inputs"/archive.name,archive.read_bytes())
    put(EVIDENCE/"original-accepted-records"/receipt_path.name,receipt_path.read_bytes())
    for name in ("verification.json","acceptance.json","dependency-acceptance.json",
                 "prefix-object-recovery-official-replay.json","prefix-object-recovery-imported-audit.json",
                 "official-checker-identity.json","actual-kernel-replay-ok.json"):
        put(EVIDENCE/"original92"/name,bodies[name])
    record("original-foundation-import.json",{"status":"REUSED_ORIGINAL_ACCEPTED_SOURCE_OBJECTS",
        "selected_modules":[FOUNDATION],"source_object_files":2,
        "historical_archive_modules":[FOUNDATION,PREFIX],"unused_prefix_not_restored":True,
        "original_archive_sha256":digest(archive),"original_manifest_sha256":digest(manifest_path),
        "original_manifest_members_checked":66,"original_foundation_receipt_sha256":digest(receipt_path),
        "original_accepted_keys":{FOUNDATION:old[FOUNDATION]["original_accepted_key"]},
        "new_compilations":0,"new_replays":0,"new_mathematical_credit":0,
        "unused_original_f9_not_restored":True,"original_traces_kept_as_evidence_only":True,
        "ledger_written":False})
    return {FOUNDATION:old[FOUNDATION]}

def prepare():
    scope=preflight()
    closure=json.loads(CLOSURE.read_text())
    intake=json.loads(INTAKE.read_text())
    project=json.loads(PROJECT.read_text())
    WORK.mkdir(exist_ok=False)
    CONTEXT.mkdir()
    old=restore_original_imports(closure,intake)
    assert set(old)=={FOUNDATION}
    spec=importlib.util.spec_from_file_location("r95_affine_nine_original_members",HERE/"restore_original_members.py")
    adapter=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(adapter)
    adapter.ORIGIN_CACHE=origin_cache()
    extra=adapter.restore(HERE,CONTEXT,EVIDENCE,closure,old,{
        "ROOT":ROOT,"sha":sha,"digest":digest,"git":git,"check":check,"put":put,
        "record":record,"relative":relative,"is_hex":is_hex,"module_path":module_path,
        "observed_axioms":observed_axioms,"ALLOWED":ALLOWED,"FLAGS":FLAGS,"CAP":CAP,"BUDGET":BUDGET})
    assert set(extra)==set(EXPECTED_LEGACY_MODULES[1:])
    assert set(old)==set(EXPECTED_LEGACY_MODULES)
    restoration=union_module().restore(HERE,CONTEXT,EVIDENCE,WORK,old,ROOT)
    assert restoration["status"]=="VERIFIED" and restoration["provider_count"]==91 and restoration["source_object_files"]==182
    assert restoration["original_artifact_requests"]==restoration["accepted_proof_processes"]==restoration["native_processes"]==restoration["ref_mutations"]==0
    assert set(old)==set(EXPECTED_BASE_MODULES) and len(old)==91
    base_old=canonical_json(old)
    extra_path=HERE/"restore_received_git3.py"
    check(extra_path,INPUT_PINS["restore_received_git3.py"]["sha256"],INPUT_PINS["restore_received_git3.py"]["bytes"])
    extra_spec=importlib.util.spec_from_file_location("r95_received_git3_restore",extra_path)
    restore_received_git3=importlib.util.module_from_spec(extra_spec)
    extra_spec.loader.exec_module(restore_received_git3)
    extra_result=restore_received_git3.restore(HERE,CONTEXT,EVIDENCE,origin_cache(),restoration)
    assert extra_result["status"]=="VERIFIED_RECEIVED_GIT3_DATA_ONLY"
    assert extra_result["base_provider_count"]==91 and extra_result["extra_provider_count"]==3
    assert extra_result["provider_count"]==94 and extra_result["source_object_files"]==6
    assert extra_result["original_artifact_requests"]==extra_result["accepted_proof_processes"]==extra_result["native_processes"]==extra_result["ref_mutations"]==0
    assert extra_result["canonical_keys_created"]==extra_result["trace_files_created"]==0
    assert list(extra_result["providers"])==EXPECTED_EXTRA_MODULES
    union94=json.loads((HERE/"PROVIDER_UNION94.json").read_text())
    by_module={row["module"]:row for row in union94["providers"]}
    assert len(by_module)==94 and set(by_module)==set(EXPECTED_PREVIOUS_MODULES)
    for module in EXPECTED_EXTRA_MODULES:
        assert module not in old
        entry=extra_result["providers"][module]
        row=by_module[module]
        assert entry["imports"]==row["imports"] and row["restoration"]=="received_git3"
        assert row["accepted_key"] is None
        for role,suffix in (("source",".lean"),("object",".olean")):
            assert entry[role]=={k:row[role][k] for k in ("bytes","sha256")}
            check(CONTEXT/module_path(module,suffix),entry[role]["sha256"],entry[role]["bytes"])
        old[module]={"source_bytes":entry["source"]["bytes"],"source_sha256":entry["source"]["sha256"],
            "object_bytes":entry["object"]["bytes"],"object_sha256":entry["object"]["sha256"],
            "imports":entry["imports"],"restoration":row["restoration"],
            "accepted_key":row["accepted_key"],"acceptance_kind":row["acceptance_kind"]}
    assert canonical_json({m:old[m] for m in EXPECTED_BASE_MODULES})==base_old
    assert len(old)==94 and set(old)==set(EXPECTED_PREVIOUS_MODULES)
    old94_snapshot=canonical_json(old)
    restoration94={"status":"VERIFIED","provider_count":94,"source_object_files":188,
        "providers":{m:{"source":{"bytes":old[m]["source_bytes"],"sha256":old[m]["source_sha256"]},
            "object":{"bytes":old[m]["object_bytes"],"sha256":old[m]["object_sha256"]},
            "imports":old[m]["imports"]} for m in EXPECTED_PREVIOUS_MODULES},
        "original_artifact_requests":0,"accepted_proof_processes":0,"native_processes":0,"ref_mutations":0}
    existing4_path=HERE/"restore_existing_git4.py"
    check(existing4_path,INPUT_PINS["restore_existing_git4.py"]["sha256"],INPUT_PINS["restore_existing_git4.py"]["bytes"])
    existing4_spec=importlib.util.spec_from_file_location("r95_existing_git4_restore",existing4_path)
    existing4_module=importlib.util.module_from_spec(existing4_spec)
    existing4_spec.loader.exec_module(existing4_module)
    existing4_result=existing4_module.restore(HERE,CONTEXT,EVIDENCE,origin_cache(),restoration94)
    assert existing4_result["status"]=="VERIFIED_EXISTING_GIT4_DATA_ONLY"
    assert existing4_result["base_provider_count"]==94 and existing4_result["extra_provider_count"]==4
    assert existing4_result["provider_count"]==98 and existing4_result["source_object_files"]==8
    assert existing4_result["original_artifact_requests"]==existing4_result["accepted_proof_processes"]==existing4_result["native_processes"]==existing4_result["ref_mutations"]==0
    assert existing4_result["canonical_keys_created"]==existing4_result["trace_files_created"]==0
    assert list(existing4_result["providers"])==EXPECTED_EXISTING_FOUR_MODULES
    union98=json.loads((HERE/"PROVIDER_UNION98.json").read_text())
    current_by98={row["module"]:row for row in union98["providers"]}
    assert len(current_by98)==98 and set(current_by98)==set(EXPECTED_INTERMEDIATE_MODULES)
    assert union98["order"]==EXPECTED_INTERMEDIATE_MODULES
    assert all(current_by98[row["module"]]==row for row in union94["providers"])
    for module in EXPECTED_EXISTING_FOUR_MODULES:
        assert module not in old and module not in EXPECTED_MODULES
        entry=existing4_result["providers"][module]
        row=current_by98[module]
        assert entry["imports"]==row["imports"] and entry["restoration"]==row["restoration"]=="existing_git4"
        assert entry["accepted_key"] is None and row["accepted_key"] is None
        assert entry["acceptance_kind"]==row["acceptance_kind"]=="ORIGINAL_STANDALONE_ACCEPTANCE_EXISTING_GIT"
        for role,suffix in (("source",".lean"),("object",".olean")):
            assert entry[role]=={k:row[role][k] for k in ("bytes","sha256")}
            check(CONTEXT/module_path(module,suffix),entry[role]["sha256"],entry[role]["bytes"])
        old[module]={"source_bytes":entry["source"]["bytes"],"source_sha256":entry["source"]["sha256"],
            "object_bytes":entry["object"]["bytes"],"object_sha256":entry["object"]["sha256"],
            "imports":entry["imports"],"restoration":row["restoration"],
            "accepted_key":None,"acceptance_kind":row["acceptance_kind"]}
    assert canonical_json({m:old[m] for m in EXPECTED_PREVIOUS_MODULES})==old94_snapshot
    assert len(old)==98 and set(old)==set(EXPECTED_INTERMEDIATE_MODULES)
    old98_snapshot=canonical_json(old)
    restoration98={"status":"VERIFIED","provider_count":98,"source_object_files":196,
        "providers":{m:{"source":{"bytes":old[m]["source_bytes"],"sha256":old[m]["source_sha256"]},
            "object":{"bytes":old[m]["object_bytes"],"sha256":old[m]["object_sha256"]},
            "imports":old[m]["imports"]} for m in EXPECTED_INTERMEDIATE_MODULES},
        "original_artifact_requests":0,"accepted_proof_processes":0,"native_processes":0,"ref_mutations":0}
    received6_path=HERE/"restore_received_git6.py"
    check(received6_path,INPUT_PINS["restore_received_git6.py"]["sha256"],INPUT_PINS["restore_received_git6.py"]["bytes"])
    received6_spec=importlib.util.spec_from_file_location("r95_received_git6_restore",received6_path)
    received6_module=importlib.util.module_from_spec(received6_spec)
    received6_spec.loader.exec_module(received6_module)
    received6_result=received6_module.restore(HERE,CONTEXT,EVIDENCE,origin_cache(),restoration98)
    assert received6_result["status"]=="VERIFIED_RECEIVED_GIT6_DATA_ONLY"
    assert received6_result["base_provider_count"]==98 and received6_result["extra_provider_count"]==6
    assert received6_result["provider_count"]==104 and received6_result["source_object_files"]==12
    assert received6_result["original_artifact_requests"]==received6_result["accepted_proof_processes"]==received6_result["native_processes"]==received6_result["ref_mutations"]==0
    assert received6_result["canonical_keys_created"]==received6_result["trace_files_created"]==0
    assert list(received6_result["providers"])==EXPECTED_RECEIVED_SIX_MODULES
    union104=json.loads((HERE/"PROVIDER_UNION104.json").read_text())
    current_by104={row["module"]:row for row in union104["providers"]}
    assert len(current_by104)==104 and set(current_by104)==set(EXPECTED_BASE104_MODULES)
    assert union104["order"]==EXPECTED_BASE104_MODULES
    assert all(current_by104[row["module"]]==row for row in union98["providers"])
    for module in EXPECTED_RECEIVED_SIX_MODULES:
        assert module not in old and module not in EXPECTED_MODULES
        entry=received6_result["providers"][module]
        row=current_by104[module]
        assert entry["imports"]==row["imports"] and entry["restoration"]==row["restoration"]=="received_git6"
        assert entry["accepted_key"] is None and row["accepted_key"] is None
        assert entry["acceptance_kind"]==row["acceptance_kind"]=="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT"
        for role,suffix in (("source",".lean"),("object",".olean")):
            assert entry[role]=={k:row[role][k] for k in ("bytes","sha256")}
            check(CONTEXT/module_path(module,suffix),entry[role]["sha256"],entry[role]["bytes"])
        old[module]={"source_bytes":entry["source"]["bytes"],"source_sha256":entry["source"]["sha256"],
            "object_bytes":entry["object"]["bytes"],"object_sha256":entry["object"]["sha256"],
            "imports":entry["imports"],"restoration":row["restoration"],
            "accepted_key":None,"acceptance_kind":row["acceptance_kind"]}
    assert canonical_json({m:old[m] for m in EXPECTED_INTERMEDIATE_MODULES})==old98_snapshot
    assert len(old)==104 and set(old)==set(EXPECTED_BASE104_MODULES)
    old104_snapshot=canonical_json(old)
    restoration104={"status":"VERIFIED","provider_count":104,"source_object_files":208,
        "providers":{m:{"source":{"bytes":old[m]["source_bytes"],"sha256":old[m]["source_sha256"]},
            "object":{"bytes":old[m]["object_bytes"],"sha256":old[m]["object_sha256"]},
            "imports":old[m]["imports"],"accepted_key":old[m]["accepted_key"],
            "acceptance_kind":old[m]["acceptance_kind"]} for m in EXPECTED_BASE104_MODULES},
        "original_artifact_requests":0,"accepted_proof_processes":0,"native_processes":0,"ref_mutations":0}
    history6_path=HERE/"restore_received_history6.py"
    check(history6_path,INPUT_PINS["restore_received_history6.py"]["sha256"],INPUT_PINS["restore_received_history6.py"]["bytes"])
    history6_spec=importlib.util.spec_from_file_location("r95_received_history6_restore",history6_path)
    history6_module=importlib.util.module_from_spec(history6_spec)
    history6_spec.loader.exec_module(history6_module)
    history6_result=history6_module.restore(HERE,CONTEXT,EVIDENCE,origin_cache(),restoration104)
    assert history6_result["status"]=="VERIFIED_RECEIVED_HISTORY6_DATA_ONLY"
    assert history6_result["base_provider_count"]==104 and history6_result["extra_provider_count"]==6
    assert history6_result["provider_count"]==110 and history6_result["source_object_files"]==12
    assert history6_result["selected_member_count"]==48
    assert history6_result["original_artifact_requests"]==history6_result["accepted_proof_processes"]==history6_result["native_processes"]==history6_result["ref_mutations"]==0
    assert history6_result["canonical_keys_created"]==history6_result["trace_files_created"]==0
    assert list(history6_result["providers"])==EXPECTED_HISTORY6_MODULES
    union110=json.loads((HERE/"PROVIDER_UNION110.json").read_text())
    by110={row["module"]:row for row in union110["providers"]}
    assert len(by110)==110 and union110["order"]==EXPECTED_UNION110_MODULES
    assert union110["providers"][:104]==union104["providers"]
    for module in EXPECTED_HISTORY6_MODULES:
        assert module not in old and module not in EXPECTED_MODULES
        entry=history6_result["providers"][module]
        row=by110[module]
        assert entry["imports"]==row["imports"] and entry["restoration"]==row["restoration"]=="received_history6"
        assert entry["accepted_key"] is None and row["accepted_key"] is None
        assert entry["acceptance_kind"]==row["acceptance_kind"]=="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT"
        for role,suffix in (("source",".lean"),("object",".olean")):
            assert entry[role]=={k:row[role][k] for k in ("bytes","sha256")}
            check(CONTEXT/module_path(module,suffix),entry[role]["sha256"],entry[role]["bytes"])
        old[module]={"source_bytes":entry["source"]["bytes"],"source_sha256":entry["source"]["sha256"],
            "object_bytes":entry["object"]["bytes"],"object_sha256":entry["object"]["sha256"],
            "imports":entry["imports"],"restoration":row["restoration"],
            "accepted_key":None,"acceptance_kind":row["acceptance_kind"]}
    assert canonical_json({m:old[m] for m in EXPECTED_BASE104_MODULES})==old104_snapshot
    assert len(old)==110 and len(old)*2==220 and set(old)==set(EXPECTED_UNION110_MODULES)
    old110_snapshot=canonical_json(old)
    assert set(restoration94["providers"])==set(EXPECTED_PREVIOUS_MODULES)
    for module,item in restoration94["providers"].items():
        assert item["imports"]==old[module]["imports"]
        for role in ("source","object"):
            assert item[role]=={"bytes":old[module][role+"_bytes"],"sha256":old[module][role+"_sha256"]}
    record("retained94-subset.json",restoration94)
    received174_path=HERE/"restore_received_git1.py"
    check(received174_path,INPUT_PINS["restore_received_git1.py"]["sha256"],INPUT_PINS["restore_received_git1.py"]["bytes"])
    received174_spec=importlib.util.spec_from_file_location("r95_received_git1_restore",received174_path)
    received174_module=importlib.util.module_from_spec(received174_spec)
    received174_spec.loader.exec_module(received174_module)
    received174_result=received174_module.restore(HERE,CONTEXT,EVIDENCE,origin_cache(),restoration94)
    assert received174_result["status"]=="VERIFIED_RECEIVED_GIT1_DATA_ONLY"
    assert received174_result["base_provider_count"]==94 and received174_result["extra_provider_count"]==1
    assert received174_result["provider_count"]==95 and received174_result["source_object_files"]==2
    assert received174_result["original_artifact_requests"]==received174_result["accepted_proof_processes"]==received174_result["native_processes"]==received174_result["ref_mutations"]==0
    assert received174_result["canonical_keys_created"]==received174_result["trace_files_created"]==0
    assert list(received174_result["providers"])==EXPECTED_RECEIVED174_MODULES
    union111=json.loads((HERE/"PROVIDER_UNION111.json").read_text())
    by111={row["module"]:row for row in union111["providers"]}
    assert len(by111)==111 and union111["order"]==EXPECTED_UNION111_MODULES
    assert union111["providers"][:110]==union110["providers"]
    for module in EXPECTED_RECEIVED174_MODULES:
        assert module not in old and module not in EXPECTED_MODULES
        entry=received174_result["providers"][module]
        row=by111[module]
        assert entry["imports"]==row["imports"] and entry["restoration"]==row["restoration"]=="received_git1"
        assert entry["accepted_key"] is None and row["accepted_key"] is None
        assert entry["acceptance_kind"]==row["acceptance_kind"]=="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT"
        for role,suffix in (("source",".lean"),("object",".olean")):
            assert entry[role]=={k:row[role][k] for k in ("bytes","sha256")}
            check(CONTEXT/module_path(module,suffix),entry[role]["sha256"],entry[role]["bytes"])
        old[module]={"source_bytes":entry["source"]["bytes"],"source_sha256":entry["source"]["sha256"],
            "object_bytes":entry["object"]["bytes"],"object_sha256":entry["object"]["sha256"],
            "imports":entry["imports"],"restoration":row["restoration"],
            "accepted_key":None,"acceptance_kind":row["acceptance_kind"]}
    assert canonical_json({m:old[m] for m in EXPECTED_UNION110_MODULES})==old110_snapshot
    assert len(old)==111 and len(old)*2==222 and set(old)==set(EXPECTED_UNION111_MODULES)
    old111_snapshot=canonical_json(old)
    restoration111={"status":"VERIFIED","provider_count":111,"source_object_files":222,
        "providers":{m:{"source":{"bytes":old[m]["source_bytes"],"sha256":old[m]["source_sha256"]},
            "object":{"bytes":old[m]["object_bytes"],"sha256":old[m]["object_sha256"]},
            "imports":old[m]["imports"],"accepted_key":old[m]["accepted_key"],
            "acceptance_kind":old[m]["acceptance_kind"]} for m in EXPECTED_UNION111_MODULES},
        "original_artifact_requests":0,"accepted_proof_processes":0,"native_processes":0,"ref_mutations":0}
    existing3_path=HERE/"restore_existing_history3.py"
    check(existing3_path,INPUT_PINS["restore_existing_history3.py"]["sha256"],INPUT_PINS["restore_existing_history3.py"]["bytes"])
    existing3_spec=importlib.util.spec_from_file_location("r95_existing_history3_restore",existing3_path)
    existing3_module=importlib.util.module_from_spec(existing3_spec)
    existing3_spec.loader.exec_module(existing3_module)
    existing3_result=existing3_module.restore(HERE,CONTEXT,EVIDENCE,origin_cache(),restoration111)
    assert existing3_result["status"]=="VERIFIED_EXISTING_HISTORY3_DATA_ONLY"
    assert existing3_result["base_provider_count"]==111 and existing3_result["extra_provider_count"]==3
    assert existing3_result["provider_count"]==114 and existing3_result["source_object_files"]==6
    assert existing3_result["original_artifact_requests"]==existing3_result["accepted_proof_processes"]==existing3_result["native_processes"]==existing3_result["ref_mutations"]==0
    assert existing3_result["canonical_keys_created"]==existing3_result["context_trace_files_created"]==0
    assert list(existing3_result["providers"])==EXPECTED_HISTORY3_MODULES
    union114=json.loads((HERE/"PROVIDER_UNION114.json").read_text())
    by114={row["module"]:row for row in union114["providers"]}
    assert len(by114)==114 and union114["order"]==EXPECTED_UNION114_MODULES
    assert union114["providers"][:111]==union111["providers"]
    for module in EXPECTED_HISTORY3_MODULES:
        assert module not in old and module not in EXPECTED_MODULES
        entry=existing3_result["providers"][module]
        row=by114[module]
        assert entry["imports"]==row["imports"]==[FOUNDATION]
        assert entry["restoration"]==row["restoration"]=="existing_history3"
        assert entry["accepted_key"]==row["accepted_key"] and entry["acceptance_kind"]==row["acceptance_kind"]
        assert (entry["accepted_key"] is not None)==(module==PREFIX)
        for role,suffix in (("source",".lean"),("object",".olean")):
            assert entry[role]=={k:row[role][k] for k in ("bytes","sha256")}
            check(CONTEXT/module_path(module,suffix),entry[role]["sha256"],entry[role]["bytes"])
        old[module]={"source_bytes":entry["source"]["bytes"],"source_sha256":entry["source"]["sha256"],
            "object_bytes":entry["object"]["bytes"],"object_sha256":entry["object"]["sha256"],
            "imports":entry["imports"],"restoration":row["restoration"],
            "accepted_key":row["accepted_key"],"acceptance_kind":row["acceptance_kind"]}
    assert canonical_json({m:old[m] for m in EXPECTED_UNION111_MODULES})==old111_snapshot
    assert len(old)==114 and len(old)*2==228 and set(old)==set(EXPECTED_UNION114_MODULES)
    old114_snapshot=canonical_json(old)
    restoration114={"status":"VERIFIED","provider_count":114,"source_object_files":228,
        "providers":{m:{"source":{"bytes":old[m]["source_bytes"],"sha256":old[m]["source_sha256"]},
            "object":{"bytes":old[m]["object_bytes"],"sha256":old[m]["object_sha256"]},
            "imports":old[m]["imports"],"accepted_key":old[m]["accepted_key"],
            "acceptance_kind":old[m]["acceptance_kind"]} for m in EXPECTED_UNION114_MODULES},
        "original_artifact_requests":0,"accepted_proof_processes":0,"native_processes":0,"ref_mutations":0}
    native8_path=HERE/"restore_received_native8_three.py"
    check(native8_path,INPUT_PINS["restore_received_native8_three.py"]["sha256"],INPUT_PINS["restore_received_native8_three.py"]["bytes"])
    native8_spec=importlib.util.spec_from_file_location("r95_received_native8_three_restore",native8_path)
    native8_module=importlib.util.module_from_spec(native8_spec)
    native8_spec.loader.exec_module(native8_module)
    native8_result=native8_module.restore(HERE,CONTEXT,EVIDENCE,origin_cache(),restoration114)
    assert native8_result["status"]=="VERIFIED_RECEIVED_NATIVE8_THREE_DATA_ONLY"
    assert native8_result["base_provider_count"]==114 and native8_result["extra_provider_count"]==3
    assert native8_result["provider_count"]==117 and native8_result["source_object_files"]==6
    assert native8_result["selected_member_count"]==24
    assert native8_result["original_artifact_requests"]==native8_result["accepted_proof_processes"]==native8_result["native_processes"]==native8_result["ref_mutations"]==0
    assert native8_result["canonical_keys_created"]==native8_result["trace_files_created"]==0
    assert list(native8_result["providers"])==EXPECTED_NATIVE8_THREE_MODULES
    union117=json.loads((HERE/"PROVIDER_UNION117.json").read_text())
    by117={row["module"]:row for row in union117["providers"]}
    assert len(by117)==117 and union117["order"]==EXPECTED_UNION117_MODULES
    assert union117["providers"][:114]==union114["providers"]
    for module in EXPECTED_NATIVE8_THREE_MODULES:
        assert module not in old and module not in EXPECTED_MODULES
        entry=native8_result["providers"][module]
        row=by117[module]
        assert entry["imports"]==row["imports"]
        assert entry["restoration"]==row["restoration"]=="received_native8_three"
        assert entry["accepted_key"] is None and row["accepted_key"] is None
        assert entry["acceptance_kind"]==row["acceptance_kind"]=="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT"
        for role,suffix in (("source",".lean"),("object",".olean")):
            assert entry[role]=={k:row[role][k] for k in ("bytes","sha256")}
            check(CONTEXT/module_path(module,suffix),entry[role]["sha256"],entry[role]["bytes"])
        old[module]={"source_bytes":entry["source"]["bytes"],"source_sha256":entry["source"]["sha256"],
            "object_bytes":entry["object"]["bytes"],"object_sha256":entry["object"]["sha256"],
            "imports":entry["imports"],"restoration":row["restoration"],
            "accepted_key":None,"acceptance_kind":row["acceptance_kind"]}
    assert canonical_json({m:old[m] for m in EXPECTED_UNION114_MODULES})==old114_snapshot
    assert len(old)==117 and len(old)*2==234 and set(old)==set(EXPECTED_UNION117_MODULES)
    old117_snapshot=canonical_json(old)
    restoration117={"status":"VERIFIED","provider_count":117,"source_object_files":234,
        "providers":{m:{"source":{"bytes":old[m]["source_bytes"],"sha256":old[m]["source_sha256"]},
            "object":{"bytes":old[m]["object_bytes"],"sha256":old[m]["object_sha256"]},
            "imports":old[m]["imports"],"accepted_key":old[m]["accepted_key"],
            "acceptance_kind":old[m]["acceptance_kind"]} for m in EXPECTED_UNION117_MODULES},
        "original_artifact_requests":0,"accepted_proof_processes":0,"native_processes":0,"ref_mutations":0}
    w11_path=HERE/"restore_received_width_eleven.py"
    check(w11_path,INPUT_PINS["restore_received_width_eleven.py"]["sha256"],INPUT_PINS["restore_received_width_eleven.py"]["bytes"])
    w11_spec=importlib.util.spec_from_file_location("r95_received_width_eleven_restore",w11_path)
    w11_module=importlib.util.module_from_spec(w11_spec)
    w11_spec.loader.exec_module(w11_module)
    w11_result=w11_module.restore(HERE,CONTEXT,EVIDENCE,origin_cache(),restoration117)
    assert w11_result["status"]=="VERIFIED_RECEIVED_WIDTH_ELEVEN_DATA_ONLY"
    assert w11_result["base_provider_count"]==117 and w11_result["extra_provider_count"]==1
    assert w11_result["provider_count"]==118 and w11_result["source_object_files"]==2
    assert w11_result["selected_member_count"]==10
    assert w11_result["original_artifact_requests"]==w11_result["accepted_proof_processes"]==w11_result["native_processes"]==w11_result["ref_mutations"]==0
    assert w11_result["canonical_keys_created"]==w11_result["trace_files_created"]==0
    assert list(w11_result["providers"])==EXPECTED_WIDTH_ELEVEN_MODULES
    union118=json.loads((HERE/"PROVIDER_UNION118.json").read_text())
    by118={row["module"]:row for row in union118["providers"]}
    assert len(by118)==118 and union118["order"]==EXPECTED_UNION118_MODULES
    assert union118["providers"][:117]==union117["providers"]
    for module in EXPECTED_WIDTH_ELEVEN_MODULES:
        assert module not in old and module not in EXPECTED_MODULES
        entry=w11_result["providers"][module]
        row=by118[module]
        assert entry["imports"]==row["imports"]
        assert entry["restoration"]==row["restoration"]=="received_width_eleven"
        assert entry["accepted_key"] is None and row["accepted_key"] is None
        assert entry["acceptance_kind"]==row["acceptance_kind"]=="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT"
        for role,suffix in (("source",".lean"),("object",".olean")):
            assert entry[role]=={k:row[role][k] for k in ("bytes","sha256")}
            check(CONTEXT/module_path(module,suffix),entry[role]["sha256"],entry[role]["bytes"])
        old[module]={"source_bytes":entry["source"]["bytes"],"source_sha256":entry["source"]["sha256"],
            "object_bytes":entry["object"]["bytes"],"object_sha256":entry["object"]["sha256"],
            "imports":entry["imports"],"restoration":row["restoration"],
            "accepted_key":None,"acceptance_kind":row["acceptance_kind"]}
    assert canonical_json({m:old[m] for m in EXPECTED_UNION117_MODULES})==old117_snapshot
    assert len(old)==118 and len(old)*2==236 and set(old)==set(EXPECTED_UNION118_MODULES)
    old118_snapshot=canonical_json(old)
    restoration118={"status":"VERIFIED","provider_count":118,"source_object_files":236,
        "providers":{m:{"source":{"bytes":old[m]["source_bytes"],"sha256":old[m]["source_sha256"]},
            "object":{"bytes":old[m]["object_bytes"],"sha256":old[m]["object_sha256"]},
            "imports":old[m]["imports"],"accepted_key":old[m]["accepted_key"],
            "acceptance_kind":old[m]["acceptance_kind"]} for m in EXPECTED_UNION118_MODULES},
        "original_artifact_requests":0,"accepted_proof_processes":0,"native_processes":0,"ref_mutations":0}
    sf_path=HERE/"restore_received_small_fourth.py"
    check(sf_path,INPUT_PINS["restore_received_small_fourth.py"]["sha256"],INPUT_PINS["restore_received_small_fourth.py"]["bytes"])
    sf_spec=importlib.util.spec_from_file_location("r95_received_small_fourth_restore",sf_path)
    sf_module=importlib.util.module_from_spec(sf_spec)
    sf_spec.loader.exec_module(sf_module)
    sf_result=sf_module.restore(HERE,CONTEXT,EVIDENCE,origin_cache(),restoration118)
    assert sf_result["status"]=="VERIFIED_RECEIVED_SMALL_FOURTH_DATA_ONLY"
    assert sf_result["base_provider_count"]==118 and sf_result["extra_provider_count"]==1
    assert sf_result["provider_count"]==119 and sf_result["source_object_files"]==2
    assert sf_result["selected_member_count"]==10
    assert sf_result["original_artifact_requests"]==sf_result["accepted_proof_processes"]==sf_result["native_processes"]==sf_result["ref_mutations"]==0
    assert sf_result["canonical_keys_created"]==sf_result["trace_files_created"]==0
    assert list(sf_result["providers"])==EXPECTED_SMALL_FOURTH_MODULES
    union119=json.loads((HERE/"PROVIDER_UNION119.json").read_text())
    by119={row["module"]:row for row in union119["providers"]}
    assert len(by119)==119 and union119["order"]==EXPECTED_UNION119_MODULES
    assert union119["providers"][:118]==union118["providers"]
    for module in EXPECTED_SMALL_FOURTH_MODULES:
        assert module not in old and module not in EXPECTED_MODULES
        entry=sf_result["providers"][module]
        row=by119[module]
        assert entry["imports"]==row["imports"]
        assert entry["restoration"]==row["restoration"]=="received_small_fourth"
        assert entry["accepted_key"] is None and row["accepted_key"] is None
        assert entry["acceptance_kind"]==row["acceptance_kind"]=="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT"
        for role,suffix in (("source",".lean"),("object",".olean")):
            assert entry[role]=={k:row[role][k] for k in ("bytes","sha256")}
            check(CONTEXT/module_path(module,suffix),entry[role]["sha256"],entry[role]["bytes"])
        old[module]={"source_bytes":entry["source"]["bytes"],"source_sha256":entry["source"]["sha256"],
            "object_bytes":entry["object"]["bytes"],"object_sha256":entry["object"]["sha256"],
            "imports":entry["imports"],"restoration":row["restoration"],
            "accepted_key":None,"acceptance_kind":row["acceptance_kind"]}
    assert canonical_json({m:old[m] for m in EXPECTED_UNION118_MODULES})==old118_snapshot
    assert len(old)==119 and len(old)*2==238 and set(old)==set(EXPECTED_UNION119_MODULES)
    old119_snapshot=canonical_json(old)
    restoration119={"status":"VERIFIED","provider_count":119,"source_object_files":238,
        "providers":{m:{"source":{"bytes":old[m]["source_bytes"],"sha256":old[m]["source_sha256"]},
            "object":{"bytes":old[m]["object_bytes"],"sha256":old[m]["object_sha256"]},
            "imports":old[m]["imports"],"accepted_key":old[m]["accepted_key"],
            "acceptance_kind":old[m]["acceptance_kind"]} for m in EXPECTED_UNION119_MODULES},
        "original_artifact_requests":0,"accepted_proof_processes":0,"native_processes":0,"ref_mutations":0}
    n119_path=HERE/"restore_received_native119_three.py"
    check(n119_path,INPUT_PINS["restore_received_native119_three.py"]["sha256"],INPUT_PINS["restore_received_native119_three.py"]["bytes"])
    n119_spec=importlib.util.spec_from_file_location("r95_received_native119_three_restore",n119_path)
    n119_module=importlib.util.module_from_spec(n119_spec)
    n119_spec.loader.exec_module(n119_module)
    n119_result=n119_module.restore(HERE,CONTEXT,EVIDENCE,origin_cache(),restoration119)
    assert n119_result["status"]=="VERIFIED_RECEIVED_NATIVE119_THREE_DATA_ONLY"
    assert n119_result["base_provider_count"]==119 and n119_result["extra_provider_count"]==3
    assert n119_result["provider_count"]==122 and n119_result["source_object_files"]==6
    assert n119_result["selected_member_count"]==24
    assert n119_result["original_artifact_requests"]==n119_result["accepted_proof_processes"]==n119_result["native_processes"]==n119_result["ref_mutations"]==0
    assert n119_result["canonical_keys_created"]==n119_result["trace_files_created"]==0
    assert list(n119_result["providers"])==EXPECTED_NATIVE119_THREE_MODULES
    union122=json.loads((HERE/"PROVIDER_UNION122.json").read_text())
    by122={row["module"]:row for row in union122["providers"]}
    assert len(by122)==122 and union122["order"]==EXPECTED_UNION122_MODULES
    assert union122["providers"][:119]==union119["providers"]
    for module in EXPECTED_NATIVE119_THREE_MODULES:
        assert module not in old and module not in EXPECTED_MODULES
        entry=n119_result["providers"][module]
        row=by122[module]
        assert entry["imports"]==row["imports"]
        assert entry["restoration"]==row["restoration"]=="received_native119_three"
        assert entry["accepted_key"] is None and row["accepted_key"] is None
        assert entry["acceptance_kind"]==row["acceptance_kind"]=="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT"
        for role,suffix in (("source",".lean"),("object",".olean")):
            assert entry[role]=={k:row[role][k] for k in ("bytes","sha256")}
            check(CONTEXT/module_path(module,suffix),entry[role]["sha256"],entry[role]["bytes"])
        old[module]={"source_bytes":entry["source"]["bytes"],"source_sha256":entry["source"]["sha256"],
            "object_bytes":entry["object"]["bytes"],"object_sha256":entry["object"]["sha256"],
            "imports":entry["imports"],"restoration":row["restoration"],
            "accepted_key":None,"acceptance_kind":row["acceptance_kind"]}
    assert canonical_json({m:old[m] for m in EXPECTED_UNION119_MODULES})==old119_snapshot
    assert len(old)==122 and len(old)*2==244 and set(old)==set(EXPECTED_UNION122_MODULES)
    old122_snapshot=canonical_json(old)
    restoration122={"status":"VERIFIED","provider_count":122,"source_object_files":244,
        "providers":{m:{"source":{"bytes":old[m]["source_bytes"],"sha256":old[m]["source_sha256"]},
            "object":{"bytes":old[m]["object_bytes"],"sha256":old[m]["object_sha256"]},
            "imports":old[m]["imports"],"accepted_key":old[m]["accepted_key"],
            "acceptance_kind":old[m]["acceptance_kind"]} for m in EXPECTED_UNION122_MODULES},
        "original_artifact_requests":0,"accepted_proof_processes":0,"native_processes":0,"ref_mutations":0}
    t16_path=HERE/"restore_received_task16.py"
    check(t16_path,INPUT_PINS["restore_received_task16.py"]["sha256"],INPUT_PINS["restore_received_task16.py"]["bytes"])
    t16_spec=importlib.util.spec_from_file_location("r95_received_task16_restore",t16_path)
    t16_module=importlib.util.module_from_spec(t16_spec)
    t16_spec.loader.exec_module(t16_module)
    t16_result=t16_module.restore(HERE,CONTEXT,EVIDENCE,origin_cache(),restoration122)
    assert t16_result["status"]=="VERIFIED_RECEIVED_TASK16_DATA_ONLY"
    assert t16_result["base_provider_count"]==122 and t16_result["extra_provider_count"]==1
    assert t16_result["provider_count"]==123 and t16_result["source_object_files"]==2
    assert t16_result["selected_member_count"]==10
    assert t16_result["original_artifact_requests"]==t16_result["accepted_proof_processes"]==t16_result["native_processes"]==t16_result["ref_mutations"]==0
    assert t16_result["canonical_keys_created"]==t16_result["trace_files_created"]==0
    assert list(t16_result["providers"])==EXPECTED_TASK16_MODULES
    union123=json.loads((HERE/"PROVIDER_UNION123.json").read_text())
    by123={row["module"]:row for row in union123["providers"]}
    assert len(by123)==123 and union123["order"]==EXPECTED_UNION123_MODULES
    assert union123["providers"][:122]==union122["providers"]
    for module in EXPECTED_TASK16_MODULES:
        assert module not in old and module not in EXPECTED_MODULES
        entry=t16_result["providers"][module]
        row=by123[module]
        assert entry["imports"]==row["imports"]
        assert entry["restoration"]==row["restoration"]=="received_task16"
        assert entry["accepted_key"] is None and row["accepted_key"] is None
        assert entry["acceptance_kind"]==row["acceptance_kind"]=="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT"
        for role,suffix in (("source",".lean"),("object",".olean")):
            assert entry[role]=={k:row[role][k] for k in ("bytes","sha256")}
            check(CONTEXT/module_path(module,suffix),entry[role]["sha256"],entry[role]["bytes"])
        old[module]={"source_bytes":entry["source"]["bytes"],"source_sha256":entry["source"]["sha256"],
            "object_bytes":entry["object"]["bytes"],"object_sha256":entry["object"]["sha256"],
            "imports":entry["imports"],"restoration":row["restoration"],
            "accepted_key":None,"acceptance_kind":row["acceptance_kind"]}
    assert canonical_json({m:old[m] for m in EXPECTED_UNION122_MODULES})==old122_snapshot
    assert len(old)==123 and len(old)*2==246 and set(old)==set(EXPECTED_UNION123_MODULES)
    old123_snapshot=canonical_json(old)
    restoration123={"status":"VERIFIED","provider_count":123,"source_object_files":246,
        "providers":{m:{"source":{"bytes":old[m]["source_bytes"],"sha256":old[m]["source_sha256"]},
            "object":{"bytes":old[m]["object_bytes"],"sha256":old[m]["object_sha256"]},
            "imports":old[m]["imports"],"accepted_key":old[m]["accepted_key"],
            "acceptance_kind":old[m]["acceptance_kind"]} for m in EXPECTED_UNION123_MODULES},
        "original_artifact_requests":0,"accepted_proof_processes":0,"native_processes":0,"ref_mutations":0}
    t32_path=HERE/"restore_received_task32.py"
    check(t32_path,INPUT_PINS["restore_received_task32.py"]["sha256"],INPUT_PINS["restore_received_task32.py"]["bytes"])
    t32_spec=importlib.util.spec_from_file_location("r95_received_task32_restore",t32_path)
    t32_module=importlib.util.module_from_spec(t32_spec)
    t32_spec.loader.exec_module(t32_module)
    t32_result=t32_module.restore(HERE,CONTEXT,EVIDENCE,origin_cache(),restoration123)
    assert t32_result["status"]=="VERIFIED_RECEIVED_TASK32_DATA_ONLY"
    assert t32_result["base_provider_count"]==123 and t32_result["extra_provider_count"]==1
    assert t32_result["provider_count"]==124 and t32_result["source_object_files"]==2
    assert t32_result["selected_member_count"]==10
    assert t32_result["original_artifact_requests"]==t32_result["accepted_proof_processes"]==t32_result["native_processes"]==t32_result["ref_mutations"]==0
    assert t32_result["canonical_keys_created"]==t32_result["trace_files_created"]==0
    assert list(t32_result["providers"])==EXPECTED_TASK32_MODULES
    union124=json.loads((HERE/"PROVIDER_UNION124.json").read_text())
    by124={row["module"]:row for row in union124["providers"]}
    assert len(by124)==124 and union124["order"]==EXPECTED_UNION124_MODULES
    assert union124["providers"][:123]==union123["providers"]
    for module in EXPECTED_TASK32_MODULES:
        assert module not in old and module not in EXPECTED_MODULES
        entry=t32_result["providers"][module]
        row=by124[module]
        assert entry["imports"]==row["imports"]
        assert entry["restoration"]==row["restoration"]=="received_task32"
        assert entry["accepted_key"] is None and row["accepted_key"] is None
        assert entry["acceptance_kind"]==row["acceptance_kind"]=="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT"
        for role,suffix in (("source",".lean"),("object",".olean")):
            assert entry[role]=={k:row[role][k] for k in ("bytes","sha256")}
            check(CONTEXT/module_path(module,suffix),entry[role]["sha256"],entry[role]["bytes"])
        old[module]={"source_bytes":entry["source"]["bytes"],"source_sha256":entry["source"]["sha256"],
            "object_bytes":entry["object"]["bytes"],"object_sha256":entry["object"]["sha256"],
            "imports":entry["imports"],"restoration":row["restoration"],
            "accepted_key":None,"acceptance_kind":row["acceptance_kind"]}
    assert canonical_json({m:old[m] for m in EXPECTED_UNION123_MODULES})==old123_snapshot
    assert len(old)==124 and len(old)*2==248 and set(old)==set(EXPECTED_UNION124_MODULES)
    old124_snapshot=canonical_json(old)
    restoration124={"status":"VERIFIED","provider_count":124,"source_object_files":248,
        "providers":{m:{"source":{"bytes":old[m]["source_bytes"],"sha256":old[m]["source_sha256"]},
            "object":{"bytes":old[m]["object_bytes"],"sha256":old[m]["object_sha256"]},
            "imports":old[m]["imports"],"accepted_key":old[m]["accepted_key"],
            "acceptance_kind":old[m]["acceptance_kind"]} for m in EXPECTED_UNION124_MODULES},
        "original_artifact_requests":0,"accepted_proof_processes":0,"native_processes":0,"ref_mutations":0}
    t1926_path=HERE/"restore_received_task19_task26.py"
    check(t1926_path,INPUT_PINS["restore_received_task19_task26.py"]["sha256"],INPUT_PINS["restore_received_task19_task26.py"]["bytes"])
    t1926_spec=importlib.util.spec_from_file_location("r95_received_task19_task26_restore",t1926_path)
    t1926_module=importlib.util.module_from_spec(t1926_spec)
    t1926_spec.loader.exec_module(t1926_module)
    t1926_result=t1926_module.restore(HERE,CONTEXT,EVIDENCE,origin_cache(),restoration124)
    assert t1926_result["status"]=="VERIFIED_RECEIVED_TASK19_TASK26_DATA_ONLY"
    assert t1926_result["base_provider_count"]==124 and t1926_result["extra_provider_count"]==2
    assert t1926_result["provider_count"]==126 and t1926_result["source_object_files"]==4
    assert t1926_result["selected_member_count"]==17
    assert t1926_result["original_artifact_requests"]==t1926_result["accepted_proof_processes"]==t1926_result["native_processes"]==t1926_result["ref_mutations"]==0
    assert t1926_result["canonical_keys_created"]==t1926_result["trace_files_created"]==0
    assert list(t1926_result["providers"])==EXPECTED_TASK19_TASK26_MODULES
    union126=json.loads((HERE/"PROVIDER_UNION126.json").read_text())
    by126={row["module"]:row for row in union126["providers"]}
    assert len(by126)==126 and union126["order"]==EXPECTED_UNION126_MODULES
    assert union126["providers"][:124]==union124["providers"]
    for module in EXPECTED_TASK19_TASK26_MODULES:
        assert module not in old and module not in EXPECTED_MODULES
        entry=t1926_result["providers"][module]
        row=by126[module]
        assert entry["imports"]==row["imports"]
        assert entry["restoration"]==row["restoration"]=="received_task19_task26"
        assert entry["accepted_key"] is None and row["accepted_key"] is None
        assert entry["acceptance_kind"]==row["acceptance_kind"]=="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT"
        for role,suffix in (("source",".lean"),("object",".olean")):
            assert entry[role]=={k:row[role][k] for k in ("bytes","sha256")}
            check(CONTEXT/module_path(module,suffix),entry[role]["sha256"],entry[role]["bytes"])
        old[module]={"source_bytes":entry["source"]["bytes"],"source_sha256":entry["source"]["sha256"],
            "object_bytes":entry["object"]["bytes"],"object_sha256":entry["object"]["sha256"],
            "imports":entry["imports"],"restoration":row["restoration"],
            "accepted_key":None,"acceptance_kind":row["acceptance_kind"]}
    assert canonical_json({m:old[m] for m in EXPECTED_UNION124_MODULES})==old124_snapshot
    assert len(old)==126 and len(old)*2==252 and set(old)==set(EXPECTED_UNION126_MODULES)
    old126_snapshot=canonical_json(old)
    restoration126={"status":"VERIFIED","provider_count":126,"source_object_files":252,
        "providers":{m:{"source":{"bytes":old[m]["source_bytes"],"sha256":old[m]["source_sha256"]},
            "object":{"bytes":old[m]["object_bytes"],"sha256":old[m]["object_sha256"]},
            "imports":old[m]["imports"],"accepted_key":old[m]["accepted_key"],
            "acceptance_kind":old[m]["acceptance_kind"]} for m in EXPECTED_UNION126_MODULES},
        "original_artifact_requests":0,"accepted_proof_processes":0,"native_processes":0,"ref_mutations":0}
    f4_path=HERE/"restore_received_fourth_four_three.py"
    check(f4_path,INPUT_PINS["restore_received_fourth_four_three.py"]["sha256"],INPUT_PINS["restore_received_fourth_four_three.py"]["bytes"])
    f4_spec=importlib.util.spec_from_file_location("r95_received_fourth_four_three_restore",f4_path)
    f4_module=importlib.util.module_from_spec(f4_spec)
    f4_spec.loader.exec_module(f4_module)
    f4_result=f4_module.restore(HERE,CONTEXT,EVIDENCE,origin_cache(),restoration126)
    assert f4_result["status"]=="VERIFIED_RECEIVED_FOURTH_FOUR_THREE_DATA_ONLY"
    assert f4_result["base_provider_count"]==126 and f4_result["extra_provider_count"]==3
    assert f4_result["provider_count"]==129 and f4_result["source_object_files"]==6
    assert f4_result["selected_member_count"]==24
    assert f4_result["original_artifact_requests"]==f4_result["accepted_proof_processes"]==f4_result["native_processes"]==f4_result["ref_mutations"]==0
    assert f4_result["canonical_keys_created"]==f4_result["trace_files_created"]==0
    assert list(f4_result["providers"])==EXPECTED_FOURTH_FOUR_THREE_MODULES
    union129=json.loads((HERE/"PROVIDER_UNION129.json").read_text())
    by129={row["module"]:row for row in union129["providers"]}
    assert len(by129)==129 and union129["order"]==EXPECTED_UNION129_MODULES
    assert union129["providers"][:126]==union126["providers"]
    for module in EXPECTED_FOURTH_FOUR_THREE_MODULES:
        assert module not in old and module not in EXPECTED_MODULES
        entry=f4_result["providers"][module]
        row=by129[module]
        assert entry["imports"]==row["imports"]
        assert entry["restoration"]==row["restoration"]=="received_fourth_four_three"
        assert entry["accepted_key"] is None and row["accepted_key"] is None
        assert entry["acceptance_kind"]==row["acceptance_kind"]=="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT"
        for role,suffix in (("source",".lean"),("object",".olean")):
            assert entry[role]=={k:row[role][k] for k in ("bytes","sha256")}
            check(CONTEXT/module_path(module,suffix),entry[role]["sha256"],entry[role]["bytes"])
        old[module]={"source_bytes":entry["source"]["bytes"],"source_sha256":entry["source"]["sha256"],
            "object_bytes":entry["object"]["bytes"],"object_sha256":entry["object"]["sha256"],
            "imports":entry["imports"],"restoration":row["restoration"],
            "accepted_key":None,"acceptance_kind":row["acceptance_kind"]}
    assert canonical_json({m:old[m] for m in EXPECTED_UNION126_MODULES})==old126_snapshot
    assert len(old)==129 and len(old)*2==258 and set(old)==set(EXPECTED_UNION129_MODULES)
    old129_snapshot=canonical_json(old)
    restoration129={"status":"VERIFIED","provider_count":129,"source_object_files":258,
        "providers":{m:{"source":{"bytes":old[m]["source_bytes"],"sha256":old[m]["source_sha256"]},
            "object":{"bytes":old[m]["object_bytes"],"sha256":old[m]["object_sha256"]},
            "imports":old[m]["imports"],"accepted_key":old[m]["accepted_key"],
            "acceptance_kind":old[m]["acceptance_kind"]} for m in EXPECTED_UNION129_MODULES},
        "original_artifact_requests":0,"accepted_proof_processes":0,"native_processes":0,"ref_mutations":0}
    uf_path=HERE/"restore_received_upper_fourth_three.py"
    check(uf_path,INPUT_PINS["restore_received_upper_fourth_three.py"]["sha256"],INPUT_PINS["restore_received_upper_fourth_three.py"]["bytes"])
    uf_spec=importlib.util.spec_from_file_location("r95_received_upper_fourth_three_restore",uf_path)
    uf_module=importlib.util.module_from_spec(uf_spec)
    uf_spec.loader.exec_module(uf_module)
    uf_result=uf_module.restore(HERE,CONTEXT,EVIDENCE,origin_cache(),restoration129)
    assert uf_result["status"]=="VERIFIED_RECEIVED_UPPER_FOURTH_THREE_DATA_ONLY"
    assert uf_result["base_provider_count"]==129 and uf_result["extra_provider_count"]==3
    assert uf_result["provider_count"]==132 and uf_result["source_object_files"]==6
    assert uf_result["selected_member_count"]==24
    assert uf_result["original_artifact_requests"]==uf_result["accepted_proof_processes"]==uf_result["native_processes"]==uf_result["ref_mutations"]==0
    assert uf_result["canonical_keys_created"]==uf_result["trace_files_created"]==0
    assert list(uf_result["providers"])==EXPECTED_UPPER_FOURTH_THREE_MODULES
    union132=json.loads((HERE/"PROVIDER_UNION132.json").read_text())
    by132={row["module"]:row for row in union132["providers"]}
    assert len(by132)==132 and union132["order"]==EXPECTED_UNION132_MODULES
    assert union132["providers"][:129]==union129["providers"]
    for module in EXPECTED_UPPER_FOURTH_THREE_MODULES:
        assert module not in old and module not in EXPECTED_MODULES
        entry=uf_result["providers"][module]
        row=by132[module]
        assert entry["imports"]==row["imports"]
        assert entry["restoration"]==row["restoration"]=="received_upper_fourth_three"
        assert entry["accepted_key"] is None and row["accepted_key"] is None
        assert entry["acceptance_kind"]==row["acceptance_kind"]=="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT"
        for role,suffix in (("source",".lean"),("object",".olean")):
            assert entry[role]=={k:row[role][k] for k in ("bytes","sha256")}
            check(CONTEXT/module_path(module,suffix),entry[role]["sha256"],entry[role]["bytes"])
        old[module]={"source_bytes":entry["source"]["bytes"],"source_sha256":entry["source"]["sha256"],
            "object_bytes":entry["object"]["bytes"],"object_sha256":entry["object"]["sha256"],
            "imports":entry["imports"],"restoration":row["restoration"],
            "accepted_key":None,"acceptance_kind":row["acceptance_kind"]}
    assert canonical_json({m:old[m] for m in EXPECTED_UNION129_MODULES})==old129_snapshot
    assert len(old)==132 and len(old)*2==264 and set(old)==set(EXPECTED_UNION132_MODULES)
    old132_snapshot=canonical_json(old)
    restoration132={"status":"VERIFIED","provider_count":132,"source_object_files":264,
        "providers":{m:{"source":{"bytes":old[m]["source_bytes"],"sha256":old[m]["source_sha256"]},
            "object":{"bytes":old[m]["object_bytes"],"sha256":old[m]["object_sha256"]},
            "imports":old[m]["imports"],"accepted_key":old[m]["accepted_key"],
            "acceptance_kind":old[m]["acceptance_kind"]} for m in EXPECTED_UNION132_MODULES},
        "original_artifact_requests":0,"accepted_proof_processes":0,"native_processes":0,"ref_mutations":0}
    zi_path=HERE/"restore_received_zero_arm_incoming.py"
    check(zi_path,INPUT_PINS["restore_received_zero_arm_incoming.py"]["sha256"],INPUT_PINS["restore_received_zero_arm_incoming.py"]["bytes"])
    zi_spec=importlib.util.spec_from_file_location("r95_received_zero_arm_incoming_restore",zi_path)
    zi_module=importlib.util.module_from_spec(zi_spec)
    zi_spec.loader.exec_module(zi_module)
    zi_result=zi_module.restore(HERE,CONTEXT,EVIDENCE,origin_cache(),restoration132)
    assert zi_result["status"]=="VERIFIED_RECEIVED_ZERO_ARM_INCOMING_DATA_ONLY"
    assert zi_result["base_provider_count"]==132 and zi_result["extra_provider_count"]==1
    assert zi_result["provider_count"]==133 and zi_result["source_object_files"]==2
    assert zi_result["selected_member_count"]==10
    assert zi_result["original_artifact_requests"]==zi_result["accepted_proof_processes"]==zi_result["native_processes"]==zi_result["ref_mutations"]==0
    assert zi_result["canonical_keys_created"]==zi_result["trace_files_created"]==0
    assert list(zi_result["providers"])==EXPECTED_ZERO_ARM_INCOMING_MODULES
    union133=json.loads((HERE/"PROVIDER_UNION133.json").read_text())
    by133={row["module"]:row for row in union133["providers"]}
    assert len(by133)==133 and union133["order"]==EXPECTED_UNION133_MODULES
    assert union133["providers"][:132]==union132["providers"]
    for module in EXPECTED_ZERO_ARM_INCOMING_MODULES:
        assert module not in old and module not in EXPECTED_MODULES
        entry=zi_result["providers"][module]
        row=by133[module]
        assert entry["imports"]==row["imports"]
        assert entry["restoration"]==row["restoration"]=="received_zero_arm_incoming"
        assert entry["accepted_key"] is None and row["accepted_key"] is None
        assert entry["acceptance_kind"]==row["acceptance_kind"]=="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT"
        for role,suffix in (("source",".lean"),("object",".olean")):
            assert entry[role]=={k:row[role][k] for k in ("bytes","sha256")}
            check(CONTEXT/module_path(module,suffix),entry[role]["sha256"],entry[role]["bytes"])
        old[module]={"source_bytes":entry["source"]["bytes"],"source_sha256":entry["source"]["sha256"],
            "object_bytes":entry["object"]["bytes"],"object_sha256":entry["object"]["sha256"],
            "imports":entry["imports"],"restoration":row["restoration"],
            "accepted_key":None,"acceptance_kind":row["acceptance_kind"]}
    assert canonical_json({m:old[m] for m in EXPECTED_UNION132_MODULES})==old132_snapshot
    assert len(old)==133 and len(old)*2==266 and set(old)==set(EXPECTED_UNION133_MODULES)
    old133_snapshot=canonical_json(old)
    restoration133={"status":"VERIFIED","provider_count":133,"source_object_files":266,
        "providers":{m:{"source":{"bytes":old[m]["source_bytes"],"sha256":old[m]["source_sha256"]},
            "object":{"bytes":old[m]["object_bytes"],"sha256":old[m]["object_sha256"]},
            "imports":old[m]["imports"],"accepted_key":old[m]["accepted_key"],
            "acceptance_kind":old[m]["acceptance_kind"]} for m in EXPECTED_UNION133_MODULES},
        "original_artifact_requests":0,"accepted_proof_processes":0,"native_processes":0,"ref_mutations":0}
    rf5_path=HERE/"restore_received_return_frontier_five.py"
    check(rf5_path,INPUT_PINS["restore_received_return_frontier_five.py"]["sha256"],INPUT_PINS["restore_received_return_frontier_five.py"]["bytes"])
    rf5_spec=importlib.util.spec_from_file_location("r95_received_return_frontier_five_restore",rf5_path)
    rf5_module=importlib.util.module_from_spec(rf5_spec)
    rf5_spec.loader.exec_module(rf5_module)
    rf5_result=rf5_module.restore(HERE,CONTEXT,EVIDENCE,origin_cache(),restoration133)
    assert rf5_result["status"]=="VERIFIED_RECEIVED_RETURN_FRONTIER_FIVE_DATA_ONLY"
    assert rf5_result["base_provider_count"]==133 and rf5_result["extra_provider_count"]==5
    assert rf5_result["provider_count"]==138 and rf5_result["source_object_files"]==10
    assert rf5_result["selected_member_count"]==38
    assert rf5_result["original_artifact_requests"]==rf5_result["accepted_proof_processes"]==rf5_result["native_processes"]==rf5_result["ref_mutations"]==0
    assert rf5_result["canonical_keys_created"]==rf5_result["trace_files_created"]==0
    assert list(rf5_result["providers"])==EXPECTED_RETURN_FRONTIER_FIVE_MODULES
    union138=json.loads((HERE/"PROVIDER_UNION138.json").read_text())
    by138={row["module"]:row for row in union138["providers"]}
    assert len(by138)==138 and union138["order"]==EXPECTED_UNION138_MODULES
    assert union138["providers"][:133]==union133["providers"]
    for module in EXPECTED_RETURN_FRONTIER_FIVE_MODULES:
        assert module not in old and module not in EXPECTED_MODULES
        entry=rf5_result["providers"][module]
        row=by138[module]
        assert entry["imports"]==row["imports"]
        assert entry["restoration"]==row["restoration"]=="received_return_frontier_five"
        assert entry["accepted_key"] is None and row["accepted_key"] is None
        assert entry["acceptance_kind"]==row["acceptance_kind"]=="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT"
        for role,suffix in (("source",".lean"),("object",".olean")):
            assert entry[role]=={k:row[role][k] for k in ("bytes","sha256")}
            check(CONTEXT/module_path(module,suffix),entry[role]["sha256"],entry[role]["bytes"])
        old[module]={"source_bytes":entry["source"]["bytes"],"source_sha256":entry["source"]["sha256"],
            "object_bytes":entry["object"]["bytes"],"object_sha256":entry["object"]["sha256"],
            "imports":entry["imports"],"restoration":row["restoration"],
            "accepted_key":None,"acceptance_kind":row["acceptance_kind"]}
    assert canonical_json({m:old[m] for m in EXPECTED_UNION133_MODULES})==old133_snapshot
    assert len(old)==138 and len(old)*2==276 and set(old)==set(EXPECTED_UNION138_MODULES)
    old138_snapshot=canonical_json(old)
    restoration138={"status":"VERIFIED","provider_count":138,"source_object_files":276,
        "providers":{m:{"source":{"bytes":old[m]["source_bytes"],"sha256":old[m]["source_sha256"]},
            "object":{"bytes":old[m]["object_bytes"],"sha256":old[m]["object_sha256"]},
            "imports":old[m]["imports"],"accepted_key":old[m]["accepted_key"],
            "acceptance_kind":old[m]["acceptance_kind"]} for m in EXPECTED_UNION138_MODULES},
        "original_artifact_requests":0,"accepted_proof_processes":0,"native_processes":0,"ref_mutations":0}
    t33_path=HERE/"restore_received_task33.py"
    check(t33_path,INPUT_PINS["restore_received_task33.py"]["sha256"],INPUT_PINS["restore_received_task33.py"]["bytes"])
    t33_spec=importlib.util.spec_from_file_location("r95_received_task33_restore",t33_path)
    t33_module=importlib.util.module_from_spec(t33_spec)
    t33_spec.loader.exec_module(t33_module)
    t33_result=t33_module.restore(HERE,CONTEXT,EVIDENCE,origin_cache(),restoration138)
    assert t33_result["status"]=="VERIFIED_RECEIVED_TASK33_DATA_ONLY"
    assert t33_result["base_provider_count"]==138 and t33_result["extra_provider_count"]==1
    assert t33_result["provider_count"]==139 and t33_result["source_object_files"]==2
    assert t33_result["selected_member_count"]==10
    assert t33_result["original_artifact_requests"]==t33_result["accepted_proof_processes"]==t33_result["native_processes"]==t33_result["ref_mutations"]==0
    assert t33_result["canonical_keys_created"]==t33_result["trace_files_created"]==0
    assert list(t33_result["providers"])==EXPECTED_TASK33_MODULES
    union139=json.loads((HERE/"PROVIDER_UNION139.json").read_text())
    by139={row["module"]:row for row in union139["providers"]}
    assert len(by139)==139 and union139["order"]==EXPECTED_UNION139_MODULES
    assert union139["providers"][:138]==union138["providers"]
    for module in EXPECTED_TASK33_MODULES:
        assert module not in old and module not in EXPECTED_MODULES
        entry=t33_result["providers"][module]
        row=by139[module]
        assert entry["imports"]==row["imports"]
        assert entry["restoration"]==row["restoration"]=="received_task33"
        assert entry["accepted_key"] is None and row["accepted_key"] is None
        assert entry["acceptance_kind"]==row["acceptance_kind"]=="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT"
        for role,suffix in (("source",".lean"),("object",".olean")):
            assert entry[role]=={k:row[role][k] for k in ("bytes","sha256")}
            check(CONTEXT/module_path(module,suffix),entry[role]["sha256"],entry[role]["bytes"])
        old[module]={"source_bytes":entry["source"]["bytes"],"source_sha256":entry["source"]["sha256"],
            "object_bytes":entry["object"]["bytes"],"object_sha256":entry["object"]["sha256"],
            "imports":entry["imports"],"restoration":row["restoration"],
            "accepted_key":None,"acceptance_kind":row["acceptance_kind"]}
    assert canonical_json({m:old[m] for m in EXPECTED_UNION138_MODULES})==old138_snapshot
    assert len(old)==139 and len(old)*2==278 and set(old)==set(EXPECTED_UNION139_MODULES)

    old139_snapshot=canonical_json(old)
    restoration139={"status":"VERIFIED","provider_count":139,"source_object_files":278,
        "providers":{m:{"source":{"bytes":old[m]["source_bytes"],"sha256":old[m]["source_sha256"]},
            "object":{"bytes":old[m]["object_bytes"],"sha256":old[m]["object_sha256"]},
            "imports":old[m]["imports"],"accepted_key":old[m]["accepted_key"],
            "acceptance_kind":old[m]["acceptance_kind"]} for m in EXPECTED_UNION139_MODULES},
        "original_artifact_requests":0,"accepted_proof_processes":0,"native_processes":0,"ref_mutations":0}
    pair_path=HERE/"restore_received_task51_high_family.py"
    check(pair_path,INPUT_PINS["restore_received_task51_high_family.py"]["sha256"],INPUT_PINS["restore_received_task51_high_family.py"]["bytes"])
    pair_spec=importlib.util.spec_from_file_location("r95_received_task51_high_family_restore",pair_path)
    pair_module=importlib.util.module_from_spec(pair_spec)
    pair_spec.loader.exec_module(pair_module)
    pair_result=pair_module.restore(HERE,CONTEXT,EVIDENCE,origin_cache(),restoration139)
    assert pair_result["status"]=="VERIFIED_RECEIVED_TASK51_HIGH_FAMILY_DATA_ONLY"
    assert pair_result["base_provider_count"]==139 and pair_result["extra_provider_count"]==2
    assert pair_result["provider_count"]==141 and pair_result["source_object_files"]==4
    assert pair_result["selected_member_count"]==17
    assert pair_result["original_artifact_requests"]==pair_result["accepted_proof_processes"]==pair_result["native_processes"]==pair_result["ref_mutations"]==0
    assert pair_result["canonical_keys_created"]==pair_result["trace_files_created"]==0
    assert list(pair_result["providers"])==EXPECTED_TASK51_HIGH_FAMILY_MODULES
    union141=json.loads((HERE/"PROVIDER_UNION141.json").read_text())
    by141={row["module"]:row for row in union141["providers"]}
    assert len(by141)==141 and union141["order"]==EXPECTED_UNION141_MODULES
    assert union141["providers"][:139]==union139["providers"]
    for module in EXPECTED_TASK51_HIGH_FAMILY_MODULES:
        assert module not in old and module not in EXPECTED_MODULES
        entry=pair_result["providers"][module]
        row=by141[module]
        assert entry["imports"]==row["imports"]
        assert entry["restoration"]==row["restoration"]=="received_task51_high_family"
        assert entry["accepted_key"] is None and row["accepted_key"] is None
        assert entry["acceptance_kind"]==row["acceptance_kind"]=="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT"
        for role,suffix in (("source",".lean"),("object",".olean")):
            assert entry[role]=={k:row[role][k] for k in ("bytes","sha256")}
            check(CONTEXT/module_path(module,suffix),entry[role]["sha256"],entry[role]["bytes"])
        old[module]={"source_bytes":entry["source"]["bytes"],"source_sha256":entry["source"]["sha256"],
            "object_bytes":entry["object"]["bytes"],"object_sha256":entry["object"]["sha256"],
            "imports":entry["imports"],"restoration":row["restoration"],
            "accepted_key":None,"acceptance_kind":row["acceptance_kind"]}
    assert canonical_json({m:old[m] for m in EXPECTED_UNION139_MODULES})==old139_snapshot
    assert len(old)==141 and len(old)*2==282 and set(old)==set(EXPECTED_UNION141_MODULES)

    old141_snapshot=canonical_json(old)
    restoration141={"status":"VERIFIED","provider_count":141,"source_object_files":282,
        "providers":{m:{"source":{"bytes":old[m]["source_bytes"],"sha256":old[m]["source_sha256"]},
            "object":{"bytes":old[m]["object_bytes"],"sha256":old[m]["object_sha256"]},
            "imports":old[m]["imports"],"accepted_key":old[m]["accepted_key"],
            "acceptance_kind":old[m]["acceptance_kind"]} for m in EXPECTED_UNION141_MODULES},
        "original_artifact_requests":0,"accepted_proof_processes":0,"native_processes":0,"ref_mutations":0}
    seven_path=HERE/"restore_selected_history_seven.py"
    check(seven_path,INPUT_PINS["restore_selected_history_seven.py"]["sha256"],INPUT_PINS["restore_selected_history_seven.py"]["bytes"])
    seven_spec=importlib.util.spec_from_file_location("r95_selected_history_seven_restore",seven_path)
    seven_module=importlib.util.module_from_spec(seven_spec)
    seven_spec.loader.exec_module(seven_module)
    seven_result=seven_module.restore(HERE,CONTEXT,EVIDENCE,origin_cache(),restoration141)
    assert seven_result["status"]=="VERIFIED_RECEIVED_SELECTED_HISTORY_SEVEN_DATA_ONLY"
    assert seven_result["base_provider_count"]==141 and seven_result["extra_provider_count"]==7
    assert seven_result["provider_count"]==148 and seven_result["source_object_files"]==14
    assert seven_result["selected_member_count"]==55 and seven_result["selected_member_bytes"]==15768213
    for key in ("original_artifact_requests","original_endpoint_requests","accepted_proof_processes","native_processes","canonical_keys_created","trace_files_created","ref_mutations"):
        assert seven_result[key]==0
    assert list(seven_result["providers"])==EXPECTED_SELECTED_HISTORY_SEVEN_MODULES
    union148=json.loads((HERE/"PROVIDER_UNION148.json").read_text())
    by148={row["module"]:row for row in union148["providers"]}
    assert len(by148)==148 and union148["order"]==EXPECTED_OLD_MODULES
    assert union148["providers"][:141]==union141["providers"]
    for module in EXPECTED_SELECTED_HISTORY_SEVEN_MODULES:
        assert module not in old and module not in EXPECTED_MODULES
        entry,row=seven_result["providers"][module],by148[module]
        assert entry["imports"]==row["imports"] and entry["restoration"]==row["restoration"]
        assert entry["accepted_key"] is None and row["accepted_key"] is None
        assert entry["acceptance_kind"]==row["acceptance_kind"]
        for role,suffix in (("source",".lean"),("object",".olean")):
            assert entry[role]=={k:row[role][k] for k in ("bytes","sha256")}
            check(CONTEXT/module_path(module,suffix),entry[role]["sha256"],entry[role]["bytes"])
        old[module]={"source_bytes":entry["source"]["bytes"],"source_sha256":entry["source"]["sha256"],
            "object_bytes":entry["object"]["bytes"],"object_sha256":entry["object"]["sha256"],
            "imports":entry["imports"],"restoration":row["restoration"],
            "accepted_key":None,"acceptance_kind":row["acceptance_kind"]}
    assert canonical_json({m:old[m] for m in EXPECTED_UNION141_MODULES})==old141_snapshot
    assert len(old)==148 and len(old)*2==296 and set(old)==set(EXPECTED_OLD_MODULES)

    provider=provider_module()
    config={"archives":closure["providers"],"runtime":closure["runtime"]}
    assert set(config["archives"])=={"runtime"}
    token=os.environ.get("GITHUB_TOKEN","")
    assert token, "read-only repository/artifact token is required"
    inputs=provider.Inputs(config,ROOT,WORK/"inputs",token)
    complete=False
    try:
        runtime_root=provider.restore_runtime(inputs,WORK)
        toolchain={}
        for role,item in closure["toolchain"].items():
            path=runtime_root/relative(closure["runtime"][role+"_path"])
            check(path,item["sha256"])
            toolchain[role]={"path":str(path),"sha256":item["sha256"]}
        standard=[]
        for item in closure["standard_imports"]:
            path=runtime_root/"runtime/toolchain/lib/lean"/module_path(item["module"],".olean")
            check(path,item["sha256"])
            standard.append({"module":item["module"],"path":str(path),"sha256":item["sha256"]})
        put(EVIDENCE/"runtime_manifest.original.json",(WORK/"runtime_manifest.json").read_bytes())
        dependencies={}
        for module,item in old.items():
            source=CONTEXT/module_path(module,".lean")
            obj=CONTEXT/module_path(module,".olean")
            dependencies[module]={"source":file_binding(source),"object":file_binding(obj),
                "source_relative_path":str(source.relative_to(CONTEXT)),
                "object_relative_path":str(obj.relative_to(CONTEXT))}
            assert dependencies[module]["source"]["sha256"]==item["source_sha256"]
            assert dependencies[module]["object"]["sha256"]==item["object_sha256"]
        assert len(dependencies)==148 and set(dependencies)==set(EXPECTED_OLD_MODULES)
        for index,target in enumerate(scope["targets"],1):
            source=CONTEXT/module_path(target["module"],".lean")
            put(source,(ROOT/target["source_path"]).read_bytes());source.chmod(0o444)
            assert not source.with_suffix(".olean").exists()
            put(EVIDENCE/"target-sources"/(str(module_path(target["module"],".lean"))+".txt"),source.read_bytes())
            audit_name="ImportedAudit"+str(index)+".lean"
            put(CONTEXT/audit_name,(ROOT/target["audit_path"]).read_bytes())
            put(EVIDENCE/(audit_name+".txt"),(ROOT/target["audit_path"]).read_bytes())
        assert not list(CONTEXT.rglob("*.trace"))
        assert not list(CONTEXT.rglob("kernel-replay-ok.json"))
        record("dependency-context.json",{
            "status":"RESTORED_ORIGINAL_ACCEPTED_CONTEXT","mode":"standalone",
            "head":git("rev-parse","HEAD").decode().strip(),"scope_sha256":digest(SCOPE),
            "closure_sha256":digest(CLOSURE),"intake_sha256":digest(INTAKE),
            "project_closure_sha256":digest(PROJECT),"original_input_provenance":project["old_modules"],
            "additional_original_imports_sha256":digest(HERE/"ADDITIONAL_ORIGINAL_IMPORTS.json"),
            "additional_original_restorer_sha256":digest(HERE/"restore_original_members.py"),
            "union_restorer_sha256":digest(HERE/"restore_union91.py"),
            "base_provider_union_sha256":digest(HERE/"PROVIDER_UNION.json"),
            "provider_union_sha256":digest(HERE/"PROVIDER_UNION148.json"),
            "previous_provider_union_sha256":digest(HERE/"PROVIDER_UNION94.json"),
            "intermediate_provider_union_sha256":digest(HERE/"PROVIDER_UNION98.json"),
            "existing_git4_restorer_sha256":digest(HERE/"restore_existing_git4.py"),
            "existing_git4_plan_sha256":digest(HERE/"EXTRA_EXISTING_GIT4_PLAN.json"),
            "existing_git4_result_sha256":digest(EVIDENCE/"EXTRA_EXISTING_GIT4_RESULT.json"),
            "received_git6_restorer_sha256":digest(HERE/"restore_received_git6.py"),
            "received_git6_plan_sha256":digest(HERE/"EXTRA_RECEIVED_GIT6_PLAN.json"),
            "received_git6_result_sha256":digest(EVIDENCE/"EXTRA_RECEIVED_GIT6_RESULT.json"),
            "history104_provider_union_sha256":digest(HERE/"PROVIDER_UNION104.json"),
            "history110_provider_union_sha256":digest(HERE/"PROVIDER_UNION110.json"),
            "history111_provider_union_sha256":digest(HERE/"PROVIDER_UNION111.json"),
            "received_history6_restorer_sha256":digest(HERE/"restore_received_history6.py"),
            "received_history6_plan_sha256":digest(HERE/"EXTRA_RECEIVED_HISTORY6_PLAN.json"),
            "received_history6_result_sha256":digest(EVIDENCE/"EXTRA_RECEIVED_HISTORY6_RESULT.json"),
            "received_history_case_sha256":{case:digest(HERE/"received-history-groups"/case/"CASE.json") for case in EXPECTED_HISTORY_CASES},
            "received174_restorer_sha256":digest(HERE/"restore_received_git1.py"),
            "received174_plan_sha256":digest(HERE/"EXTRA_RECEIVED_GIT1_PLAN.json"),
            "received174_case_sha256":digest(HERE/"RECEIVED174_ORIGINAL_CASE.json"),
            "received174_result_sha256":digest(EVIDENCE/"EXTRA_RECEIVED_GIT1_RESULT.json"),
            "received174_base_provider_count":94,
            "received174_base_certificate_sha256":digest(EVIDENCE/"retained94-subset.json"),
            "existing_history3_restorer_sha256":digest(HERE/"restore_existing_history3.py"),
            "existing_history3_plan_sha256":digest(HERE/"EXTRA_EXISTING_HISTORY3_PLAN.json"),
            "existing_history3_result_sha256":digest(EVIDENCE/"EXTRA_EXISTING_HISTORY3_RESULT.json"),
            "history114_provider_union_sha256":digest(HERE/"PROVIDER_UNION114.json"),
            "received_native8_three_restorer_sha256":digest(HERE/"restore_received_native8_three.py"),
            "received_native8_three_plan_sha256":digest(HERE/"EXTRA_RECEIVED_NATIVE8_THREE_PLAN.json"),
            "received_native8_three_result_sha256":digest(EVIDENCE/"EXTRA_RECEIVED_NATIVE8_THREE_RESULT.json"),
            "received_native8_case_sha256":{case:digest(HERE/"received-native8-groups"/case/"CASE.json") for case in EXPECTED_NATIVE8_CASES},
            "history117_provider_union_sha256":digest(HERE/"PROVIDER_UNION117.json"),
            "received_width_eleven_restorer_sha256":digest(HERE/"restore_received_width_eleven.py"),
            "received_width_eleven_plan_sha256":digest(HERE/"EXTRA_RECEIVED_WIDTH_ELEVEN_PLAN.json"),
            "received_width_eleven_result_sha256":digest(EVIDENCE/"EXTRA_RECEIVED_WIDTH_ELEVEN_RESULT.json"),
            "received_width_eleven_case_sha256":{case:digest(HERE/"received-width-eleven-groups"/case/"CASE.json") for case in EXPECTED_WIDTH_ELEVEN_CASES},
            "history118_provider_union_sha256":digest(HERE/"PROVIDER_UNION118.json"),
            "received_small_fourth_restorer_sha256":digest(HERE/"restore_received_small_fourth.py"),
            "received_small_fourth_plan_sha256":digest(HERE/"EXTRA_RECEIVED_SMALL_FOURTH_PLAN.json"),
            "received_small_fourth_result_sha256":digest(EVIDENCE/"EXTRA_RECEIVED_SMALL_FOURTH_RESULT.json"),
            "received_small_fourth_case_sha256":{case:digest(HERE/"received-small-fourth-groups"/case/"CASE.json") for case in EXPECTED_SMALL_FOURTH_CASES},
            "history119_provider_union_sha256":digest(HERE/"PROVIDER_UNION119.json"),
            "received_native119_three_restorer_sha256":digest(HERE/"restore_received_native119_three.py"),
            "received_native119_three_plan_sha256":digest(HERE/"EXTRA_RECEIVED_NATIVE119_THREE_PLAN.json"),
            "received_native119_three_result_sha256":digest(EVIDENCE/"EXTRA_RECEIVED_NATIVE119_THREE_RESULT.json"),
            "received_native119_three_case_sha256":{case:digest(HERE/"received-native119-groups"/case/"CASE.json") for case in EXPECTED_NATIVE119_CASES},
            "history122_provider_union_sha256":digest(HERE/"PROVIDER_UNION122.json"),
            "received_task16_restorer_sha256":digest(HERE/"restore_received_task16.py"),
            "received_task16_plan_sha256":digest(HERE/"EXTRA_RECEIVED_TASK16_PLAN.json"),
            "received_task16_result_sha256":digest(EVIDENCE/"EXTRA_RECEIVED_TASK16_RESULT.json"),
            "received_task16_case_sha256":{case:digest(HERE/"received-task16-groups"/case/"CASE.json") for case in EXPECTED_TASK16_CASES},
            "history123_provider_union_sha256":digest(HERE/"PROVIDER_UNION123.json"),
            "received_task32_restorer_sha256":digest(HERE/"restore_received_task32.py"),
            "received_task32_plan_sha256":digest(HERE/"EXTRA_RECEIVED_TASK32_PLAN.json"),
            "received_task32_result_sha256":digest(EVIDENCE/"EXTRA_RECEIVED_TASK32_RESULT.json"),
            "received_task32_case_sha256":{case:digest(HERE/"received-task32-groups"/case/"CASE.json") for case in EXPECTED_TASK32_CASES},
            "history124_provider_union_sha256":digest(HERE/"PROVIDER_UNION124.json"),
            "received_task19_task26_restorer_sha256":digest(HERE/"restore_received_task19_task26.py"),
            "received_task19_task26_plan_sha256":digest(HERE/"EXTRA_RECEIVED_TASK19_TASK26_PLAN.json"),
            "received_task19_task26_result_sha256":digest(EVIDENCE/"EXTRA_RECEIVED_TASK19_TASK26_RESULT.json"),
            "received_task19_task26_case_sha256":{case:digest(HERE/"received-task19-task26-groups"/case/"CASE.json") for case in EXPECTED_TASK19_TASK26_CASES},
            "task19_task26_transport_exception_sha256":digest(HERE/"TASK19_TASK26_TRANSPORT_EXCEPTION.json"),
            "history126_provider_union_sha256":digest(HERE/"PROVIDER_UNION126.json"),
            "received_fourth_four_three_restorer_sha256":digest(HERE/"restore_received_fourth_four_three.py"),
            "received_fourth_four_three_plan_sha256":digest(HERE/"EXTRA_RECEIVED_FOURTH_FOUR_THREE_PLAN.json"),
            "received_fourth_four_three_result_sha256":digest(EVIDENCE/"EXTRA_RECEIVED_FOURTH_FOUR_THREE_RESULT.json"),
            "received_fourth_four_three_case_sha256":{case:digest(HERE/"received-fourth-four-groups"/case/"CASE.json") for case in EXPECTED_FOURTH_FOUR_THREE_CASES},
            "history129_provider_union_sha256":digest(HERE/"PROVIDER_UNION129.json"),
            "received_upper_fourth_three_restorer_sha256":digest(HERE/"restore_received_upper_fourth_three.py"),
            "received_upper_fourth_three_plan_sha256":digest(HERE/"EXTRA_RECEIVED_UPPER_FOURTH_THREE_PLAN.json"),
            "received_upper_fourth_three_result_sha256":digest(EVIDENCE/"EXTRA_RECEIVED_UPPER_FOURTH_THREE_RESULT.json"),
            "received_upper_fourth_three_case_sha256":{case:digest(HERE/"received-upper-fourth-groups"/case/"CASE.json") for case in EXPECTED_UPPER_FOURTH_THREE_CASES},
            "history132_provider_union_sha256":digest(HERE/"PROVIDER_UNION132.json"),
            "received_zero_arm_incoming_restorer_sha256":digest(HERE/"restore_received_zero_arm_incoming.py"),
            "received_zero_arm_incoming_plan_sha256":digest(HERE/"EXTRA_RECEIVED_ZERO_ARM_INCOMING_PLAN.json"),
            "received_zero_arm_incoming_result_sha256":digest(EVIDENCE/"EXTRA_RECEIVED_ZERO_ARM_INCOMING_RESULT.json"),
            "received_zero_arm_incoming_case_sha256":{case:digest(HERE/"received-zero-arm-incoming-groups"/case/"CASE.json") for case in EXPECTED_ZERO_ARM_INCOMING_CASES},
            "history133_provider_union_sha256":digest(HERE/"PROVIDER_UNION133.json"),
            "received_return_frontier_five_restorer_sha256":digest(HERE/"restore_received_return_frontier_five.py"),
            "received_return_frontier_five_plan_sha256":digest(HERE/"EXTRA_RECEIVED_RETURN_FRONTIER_FIVE_PLAN.json"),
            "received_return_frontier_five_result_sha256":digest(EVIDENCE/"EXTRA_RECEIVED_RETURN_FRONTIER_FIVE_RESULT.json"),
            "received_return_frontier_five_case_sha256":{case:digest(HERE/"received-return-frontier-five-groups"/case/"CASE.json") for case in EXPECTED_RETURN_FRONTIER_FIVE_CASES},
            "history138_provider_union_sha256":digest(HERE/"PROVIDER_UNION138.json"),
            "received_task33_restorer_sha256":digest(HERE/"restore_received_task33.py"),
            "received_task33_plan_sha256":digest(HERE/"EXTRA_RECEIVED_TASK33_PLAN.json"),
            "received_task33_result_sha256":digest(EVIDENCE/"EXTRA_RECEIVED_TASK33_RESULT.json"),
            "received_task33_case_sha256":{case:digest(HERE/"received-task33-groups"/case/"CASE.json") for case in EXPECTED_TASK33_CASES},
            "received_task33_context_subset_sha256":digest(HERE/"TASK33_CONTEXT_SUBSET.json"),
            "history139_provider_union_sha256":digest(HERE/"PROVIDER_UNION139.json"),
            "received_task51_high_family_restorer_sha256":digest(HERE/"restore_received_task51_high_family.py"),
            "received_task51_high_family_plan_sha256":digest(HERE/"EXTRA_RECEIVED_TASK51_HIGH_FAMILY_PLAN.json"),
            "received_task51_high_family_result_sha256":digest(EVIDENCE/"EXTRA_RECEIVED_TASK51_HIGH_FAMILY_RESULT.json"),
            "history141_provider_union_sha256":digest(HERE/"PROVIDER_UNION141.json"),
            "history147_provider_union_sha256":digest(HERE/"PROVIDER_UNION147.json"),
            "selected_history_seven_provider_count":7,
            "selected_history_seven_restorer_sha256":digest(HERE/"restore_selected_history_seven.py"),
            "selected_history_seven_plan_sha256":digest(HERE/"SELECTED_HISTORY_SEVEN_PLAN.json"),
            "selected_history_six_plan_sha256":digest(HERE/"EXTRA_RECEIVED_SELECTED_HISTORY_SIX_PLAN.json"),
            "selected_history_six_case_sha256":digest(HERE/"received-selected-history-six-groups/run-52449463788/CASE.json"),
            "selected_history_seven_result_sha256":digest(EVIDENCE/"EXTRA_SELECTED_HISTORY_SEVEN_RESULT.json"),
            "received_task51_high_family_case_sha256":{case:digest(HERE/"received-task51-high-family-groups"/case/"CASE.json") for case in EXPECTED_TASK51_HIGH_FAMILY_CASES},
            "received_original_validator_sha256":digest(HERE/"validate_received_originals.py"),
            "received_case_sha256":{case:digest(HERE/"received-groups"/case/"CASE.json") for case in EXPECTED_RECEIVED_CASES},
            "existing_git_restorer_sha256":digest(HERE/"restore_received_git3.py"),
            "existing_git_plan_sha256":digest(HERE/"EXTRA_PROVIDER_RESTORATION_PLAN.json"),
            "existing_git_result_sha256":digest(EVIDENCE/"EXTRA_RECEIVED_GIT3_RESULT.json"),
            "received1912_descriptor_sha256":digest(HERE/"RECEIVED_1912.json"),
            "union_restoration_result_sha256":digest(EVIDENCE/"union91-restoration/RESTORATION_RESULT.json"),
            "dependencies":dependencies,"toolchain":toolchain,"standard_imports":standard,
            "checker_source_commit":closure["runtime"]["checker_commit"],
            "old_module_count":148,"provider_union_count":148,"base_provider_union_count":91,"existing_git_provider_count":3,"existing_git4_provider_count":4,"received_git6_provider_count":6,
            "received_history6_provider_count":6,"received174_provider_count":1,"existing_history3_provider_count":3,
            "received_native8_three_provider_count":3,"received_width_eleven_provider_count":1,"received_small_fourth_provider_count":1,"received_native119_three_provider_count":3,"received_task16_provider_count":1,"received_task32_provider_count":1,"received_task19_task26_provider_count":2,"received_fourth_four_three_provider_count":3,"received_upper_fourth_three_provider_count":3,"received_zero_arm_incoming_provider_count":1,"received_return_frontier_five_provider_count":5,"received_task33_provider_count":1,"received_task51_high_family_provider_count":2,
            "legacy_module_count":6,"legacy_graft_count":111,
            "receiver_original_requests":0,"old_builds":0,"old_replays":0,"new_tool_builds":0,
            "source_object_files":296,"lake_trace_synthesized":False,"ledger_written":False})
        complete=True
    finally:
        record("provider-downloads.json",{"complete":complete,"records":inputs.records,
            "original_provider_sha256":PROVIDER_SHA,"new_native_processes":0})

def native_limits():
    assert len(os.sched_getaffinity(0))==1
    assert os.environ.get("LEAN_NUM_THREADS")=="1"
    assert os.environ.get("KERNEL_REPLAY_JOBS")=="1"
    assert os.environ.get("KERNEL_REPLAY_BATCH_SIZE")=="1"
    assert 0<resource.getrlimit(resource.RLIMIT_AS)[0]<=CAP
    assert 0<resource.getrlimit(resource.RLIMIT_CPU)[0]<=BUDGET

def child_limits():
    resource.setrlimit(resource.RLIMIT_AS,(CAP,CAP))
    resource.setrlimit(resource.RLIMIT_CPU,(BUDGET,BUDGET))
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))

def observed_axioms(raw):
    result={}
    for name,values in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",raw):
        assert name not in result, "duplicate endpoint axiom output"
        result[name]=sorted(v.strip() for v in values.split(",") if v.strip())
    for name in re.findall(r"'([^']+)' does not depend on any axioms",raw):
        assert name not in result, "duplicate endpoint axiom output"
        result[name]=[]
    assert all(set(v)<=ALLOWED for v in result.values()), "unapproved axiom"
    return result

class NativeGate:
    def __init__(self,scope):
        self.scope=scope
        self.bound=json.loads((EVIDENCE/"dependency-context.json").read_text())
        assert self.bound["status"]=="RESTORED_ORIGINAL_ACCEPTED_CONTEXT"
        assert self.bound["head"]==git("rev-parse","HEAD").decode().strip()
        assert self.bound["scope_sha256"]==digest(SCOPE)
        assert self.bound["closure_sha256"]==digest(CLOSURE) and self.bound["intake_sha256"]==digest(INTAKE)
        assert self.bound["old_module_count"]==self.bound["provider_union_count"]==148 and len(self.bound["dependencies"])==148
        assert set(self.bound["dependencies"])==set(EXPECTED_OLD_MODULES)
        assert self.bound["legacy_module_count"]==6 and self.bound["legacy_graft_count"]==111
        assert self.bound["source_object_files"]==296 and self.bound["receiver_original_requests"]==0
        assert self.bound["additional_original_imports_sha256"]==digest(HERE/"ADDITIONAL_ORIGINAL_IMPORTS.json")
        assert self.bound["additional_original_restorer_sha256"]==digest(HERE/"restore_original_members.py")
        assert self.bound["project_closure_sha256"]==digest(PROJECT)
        assert self.bound["union_restorer_sha256"]==digest(HERE/"restore_union91.py")
        assert self.bound["base_provider_union_count"]==91 and self.bound["existing_git_provider_count"]==3
        assert self.bound["base_provider_union_sha256"]==digest(HERE/"PROVIDER_UNION.json")
        assert self.bound["provider_union_sha256"]==digest(HERE/"PROVIDER_UNION148.json")
        assert self.bound["previous_provider_union_sha256"]==digest(HERE/"PROVIDER_UNION94.json")
        assert self.bound["intermediate_provider_union_sha256"]==digest(HERE/"PROVIDER_UNION98.json")
        assert self.bound["existing_git4_provider_count"]==4 and self.bound["received_git6_provider_count"]==6
        assert self.bound["existing_git4_restorer_sha256"]==digest(HERE/"restore_existing_git4.py")
        assert self.bound["existing_git4_plan_sha256"]==digest(HERE/"EXTRA_EXISTING_GIT4_PLAN.json")
        assert self.bound["received_git6_restorer_sha256"]==digest(HERE/"restore_received_git6.py")
        assert self.bound["received_git6_plan_sha256"]==digest(HERE/"EXTRA_RECEIVED_GIT6_PLAN.json")
        assert self.bound["received_original_validator_sha256"]==digest(HERE/"validate_received_originals.py")
        assert self.bound["received_case_sha256"]=={case:digest(HERE/"received-groups"/case/"CASE.json") for case in EXPECTED_RECEIVED_CASES}
        assert self.bound["existing_git_restorer_sha256"]==digest(HERE/"restore_received_git3.py")
        assert self.bound["existing_git_plan_sha256"]==digest(HERE/"EXTRA_PROVIDER_RESTORATION_PLAN.json")
        assert self.bound["received1912_descriptor_sha256"]==digest(HERE/"RECEIVED_1912.json")
        restored=EVIDENCE/"union91-restoration/RESTORATION_RESULT.json"
        assert self.bound["union_restoration_result_sha256"]==digest(restored)
        restored_result=json.loads(restored.read_text())
        assert restored_result["status"]=="VERIFIED" and restored_result["provider_count"]==91
        assert restored_result["source_object_files"]==182 and restored_result["original_artifact_requests"]==0
        assert restored_result["accepted_proof_processes"]==restored_result["native_processes"]==0
        assert set(restored_result["providers"])==set(EXPECTED_BASE_MODULES)
        extra_path=EVIDENCE/"EXTRA_RECEIVED_GIT3_RESULT.json"
        assert self.bound["existing_git_result_sha256"]==digest(extra_path)
        extra_result=json.loads(extra_path.read_text())
        assert extra_result["status"]=="VERIFIED_RECEIVED_GIT3_DATA_ONLY"
        assert extra_result["base_provider_count"]==91 and extra_result["extra_provider_count"]==3
        assert extra_result["provider_count"]==94 and extra_result["source_object_files"]==6
        assert extra_result["original_artifact_requests"]==extra_result["accepted_proof_processes"]==extra_result["native_processes"]==extra_result["ref_mutations"]==0
        assert extra_result["canonical_keys_created"]==extra_result["trace_files_created"]==0
        assert set(extra_result["providers"])==set(EXPECTED_EXTRA_MODULES)
        existing_git4_path=EVIDENCE/"EXTRA_EXISTING_GIT4_RESULT.json"
        assert self.bound["existing_git4_result_sha256"]==digest(existing_git4_path)
        existing_git4_result=json.loads(existing_git4_path.read_text())
        assert existing_git4_result["status"]=="VERIFIED_EXISTING_GIT4_DATA_ONLY"
        assert existing_git4_result["base_provider_count"]==94 and existing_git4_result["extra_provider_count"]==4
        assert existing_git4_result["provider_count"]==98 and existing_git4_result["source_object_files"]==8
        assert existing_git4_result["original_artifact_requests"]==existing_git4_result["accepted_proof_processes"]==existing_git4_result["native_processes"]==existing_git4_result["ref_mutations"]==0
        assert existing_git4_result["canonical_keys_created"]==existing_git4_result["trace_files_created"]==0
        assert set(existing_git4_result["providers"])==set(EXPECTED_EXISTING_FOUR_MODULES)
        received_git6_path=EVIDENCE/"EXTRA_RECEIVED_GIT6_RESULT.json"
        assert self.bound["received_git6_result_sha256"]==digest(received_git6_path)
        received_git6_result=json.loads(received_git6_path.read_text())
        assert received_git6_result["status"]=="VERIFIED_RECEIVED_GIT6_DATA_ONLY"
        assert received_git6_result["base_provider_count"]==98 and received_git6_result["extra_provider_count"]==6
        assert received_git6_result["provider_count"]==104 and received_git6_result["source_object_files"]==12
        assert received_git6_result["original_artifact_requests"]==received_git6_result["accepted_proof_processes"]==received_git6_result["native_processes"]==received_git6_result["ref_mutations"]==0
        assert received_git6_result["canonical_keys_created"]==received_git6_result["trace_files_created"]==0
        assert set(received_git6_result["providers"])==set(EXPECTED_RECEIVED_SIX_MODULES)
        assert self.bound["history104_provider_union_sha256"]==digest(HERE/"PROVIDER_UNION104.json")
        assert self.bound["history110_provider_union_sha256"]==digest(HERE/"PROVIDER_UNION110.json")
        assert self.bound["history111_provider_union_sha256"]==digest(HERE/"PROVIDER_UNION111.json")
        assert self.bound["received_history6_provider_count"]==6 and self.bound["received174_provider_count"]==1 and self.bound["existing_history3_provider_count"]==3
        assert self.bound["received_history6_restorer_sha256"]==digest(HERE/"restore_received_history6.py")
        assert self.bound["received_history6_plan_sha256"]==digest(HERE/"EXTRA_RECEIVED_HISTORY6_PLAN.json")
        assert self.bound["received_history_case_sha256"]=={case:digest(HERE/"received-history-groups"/case/"CASE.json") for case in EXPECTED_HISTORY_CASES}
        history6_path=EVIDENCE/"EXTRA_RECEIVED_HISTORY6_RESULT.json"
        assert self.bound["received_history6_result_sha256"]==digest(history6_path)
        history6_result=json.loads(history6_path.read_text())
        assert history6_result["status"]=="VERIFIED_RECEIVED_HISTORY6_DATA_ONLY"
        assert history6_result["base_provider_count"]==104 and history6_result["extra_provider_count"]==6
        assert history6_result["provider_count"]==110 and history6_result["source_object_files"]==12 and history6_result["selected_member_count"]==48
        assert history6_result["original_artifact_requests"]==history6_result["accepted_proof_processes"]==history6_result["native_processes"]==history6_result["ref_mutations"]==0
        assert history6_result["canonical_keys_created"]==history6_result["trace_files_created"]==0
        assert set(history6_result["providers"])==set(EXPECTED_HISTORY6_MODULES)
        assert self.bound["received174_restorer_sha256"]==digest(HERE/"restore_received_git1.py")
        assert self.bound["received174_plan_sha256"]==digest(HERE/"EXTRA_RECEIVED_GIT1_PLAN.json")
        assert self.bound["received174_case_sha256"]==digest(HERE/"RECEIVED174_ORIGINAL_CASE.json")
        assert self.bound["received174_base_provider_count"]==94
        certificate_path=EVIDENCE/"retained94-subset.json"
        assert self.bound["received174_base_certificate_sha256"]==digest(certificate_path)
        retained94=json.loads(certificate_path.read_text())
        assert retained94["status"]=="VERIFIED" and retained94["provider_count"]==94 and retained94["source_object_files"]==188
        assert retained94["original_artifact_requests"]==retained94["accepted_proof_processes"]==retained94["native_processes"]==retained94["ref_mutations"]==0
        assert set(retained94["providers"])==set(EXPECTED_PREVIOUS_MODULES)
        previous_union=json.loads((HERE/"PROVIDER_UNION94.json").read_text())
        for row in previous_union["providers"]:
            item=retained94["providers"][row["module"]]
            assert item["imports"]==row["imports"]
            assert all(item[role]=={k:row[role][k] for k in ("bytes","sha256")} for role in ("source","object"))
        received174_path=EVIDENCE/"EXTRA_RECEIVED_GIT1_RESULT.json"
        assert self.bound["received174_result_sha256"]==digest(received174_path)
        received174_result=json.loads(received174_path.read_text())
        assert received174_result["status"]=="VERIFIED_RECEIVED_GIT1_DATA_ONLY"
        assert received174_result["base_provider_count"]==94 and received174_result["extra_provider_count"]==1
        assert received174_result["provider_count"]==95 and received174_result["source_object_files"]==2
        assert received174_result["original_artifact_requests"]==received174_result["accepted_proof_processes"]==received174_result["native_processes"]==received174_result["ref_mutations"]==0
        assert received174_result["canonical_keys_created"]==received174_result["trace_files_created"]==0
        assert set(received174_result["providers"])==set(EXPECTED_RECEIVED174_MODULES)
        assert self.bound["existing_history3_restorer_sha256"]==digest(HERE/"restore_existing_history3.py")
        assert self.bound["existing_history3_plan_sha256"]==digest(HERE/"EXTRA_EXISTING_HISTORY3_PLAN.json")
        existing3_path=EVIDENCE/"EXTRA_EXISTING_HISTORY3_RESULT.json"
        assert self.bound["existing_history3_result_sha256"]==digest(existing3_path)
        existing3_result=json.loads(existing3_path.read_text())
        assert existing3_result["status"]=="VERIFIED_EXISTING_HISTORY3_DATA_ONLY"
        assert existing3_result["base_provider_count"]==111 and existing3_result["extra_provider_count"]==3
        assert existing3_result["provider_count"]==114 and existing3_result["source_object_files"]==6
        assert existing3_result["original_artifact_requests"]==existing3_result["accepted_proof_processes"]==existing3_result["native_processes"]==existing3_result["ref_mutations"]==0
        assert existing3_result["canonical_keys_created"]==existing3_result["context_trace_files_created"]==0
        assert set(existing3_result["providers"])==set(EXPECTED_HISTORY3_MODULES)
        assert self.bound["history114_provider_union_sha256"]==digest(HERE/"PROVIDER_UNION114.json")
        assert self.bound["received_native8_three_provider_count"]==3
        assert self.bound["received_native8_three_restorer_sha256"]==digest(HERE/"restore_received_native8_three.py")
        assert self.bound["received_native8_three_plan_sha256"]==digest(HERE/"EXTRA_RECEIVED_NATIVE8_THREE_PLAN.json")
        assert self.bound["received_native8_case_sha256"]=={case:digest(HERE/"received-native8-groups"/case/"CASE.json") for case in EXPECTED_NATIVE8_CASES}
        native8_path=EVIDENCE/"EXTRA_RECEIVED_NATIVE8_THREE_RESULT.json"
        assert self.bound["received_native8_three_result_sha256"]==digest(native8_path)
        native8_result=json.loads(native8_path.read_text())
        assert native8_result["status"]=="VERIFIED_RECEIVED_NATIVE8_THREE_DATA_ONLY"
        assert native8_result["base_provider_count"]==114 and native8_result["extra_provider_count"]==3
        assert native8_result["provider_count"]==117 and native8_result["source_object_files"]==6
        assert native8_result["selected_member_count"]==24
        assert native8_result["original_artifact_requests"]==native8_result["accepted_proof_processes"]==native8_result["native_processes"]==native8_result["ref_mutations"]==0
        assert native8_result["canonical_keys_created"]==native8_result["trace_files_created"]==0
        assert set(native8_result["providers"])==set(EXPECTED_NATIVE8_THREE_MODULES)
        assert self.bound["history117_provider_union_sha256"]==digest(HERE/"PROVIDER_UNION117.json")
        assert self.bound["received_width_eleven_provider_count"]==1
        assert self.bound["received_width_eleven_restorer_sha256"]==digest(HERE/"restore_received_width_eleven.py")
        assert self.bound["received_width_eleven_plan_sha256"]==digest(HERE/"EXTRA_RECEIVED_WIDTH_ELEVEN_PLAN.json")
        assert self.bound["received_width_eleven_case_sha256"]=={case:digest(HERE/"received-width-eleven-groups"/case/"CASE.json") for case in EXPECTED_WIDTH_ELEVEN_CASES}
        w11_path=EVIDENCE/"EXTRA_RECEIVED_WIDTH_ELEVEN_RESULT.json"
        assert self.bound["received_width_eleven_result_sha256"]==digest(w11_path)
        w11_result=json.loads(w11_path.read_text())
        assert w11_result["status"]=="VERIFIED_RECEIVED_WIDTH_ELEVEN_DATA_ONLY"
        assert w11_result["base_provider_count"]==117 and w11_result["extra_provider_count"]==1
        assert w11_result["provider_count"]==118 and w11_result["source_object_files"]==2
        assert w11_result["selected_member_count"]==10
        assert w11_result["original_artifact_requests"]==w11_result["accepted_proof_processes"]==w11_result["native_processes"]==w11_result["ref_mutations"]==0
        assert w11_result["canonical_keys_created"]==w11_result["trace_files_created"]==0
        assert set(w11_result["providers"])==set(EXPECTED_WIDTH_ELEVEN_MODULES)
        assert self.bound["history118_provider_union_sha256"]==digest(HERE/"PROVIDER_UNION118.json")
        assert self.bound["received_small_fourth_provider_count"]==1
        assert self.bound["received_small_fourth_restorer_sha256"]==digest(HERE/"restore_received_small_fourth.py")
        assert self.bound["received_small_fourth_plan_sha256"]==digest(HERE/"EXTRA_RECEIVED_SMALL_FOURTH_PLAN.json")
        assert self.bound["received_small_fourth_case_sha256"]=={case:digest(HERE/"received-small-fourth-groups"/case/"CASE.json") for case in EXPECTED_SMALL_FOURTH_CASES}
        sf_path=EVIDENCE/"EXTRA_RECEIVED_SMALL_FOURTH_RESULT.json"
        assert self.bound["received_small_fourth_result_sha256"]==digest(sf_path)
        sf_result=json.loads(sf_path.read_text())
        assert sf_result["status"]=="VERIFIED_RECEIVED_SMALL_FOURTH_DATA_ONLY"
        assert sf_result["base_provider_count"]==118 and sf_result["extra_provider_count"]==1
        assert sf_result["provider_count"]==119 and sf_result["source_object_files"]==2
        assert sf_result["selected_member_count"]==10
        assert sf_result["original_artifact_requests"]==sf_result["accepted_proof_processes"]==sf_result["native_processes"]==sf_result["ref_mutations"]==0
        assert sf_result["canonical_keys_created"]==sf_result["trace_files_created"]==0
        assert set(sf_result["providers"])==set(EXPECTED_SMALL_FOURTH_MODULES)
        assert self.bound["history119_provider_union_sha256"]==digest(HERE/"PROVIDER_UNION119.json")
        assert self.bound["received_native119_three_provider_count"]==3
        assert self.bound["received_native119_three_restorer_sha256"]==digest(HERE/"restore_received_native119_three.py")
        assert self.bound["received_native119_three_plan_sha256"]==digest(HERE/"EXTRA_RECEIVED_NATIVE119_THREE_PLAN.json")
        assert self.bound["received_native119_three_case_sha256"]=={case:digest(HERE/"received-native119-groups"/case/"CASE.json") for case in EXPECTED_NATIVE119_CASES}
        n119_path=EVIDENCE/"EXTRA_RECEIVED_NATIVE119_THREE_RESULT.json"
        assert self.bound["received_native119_three_result_sha256"]==digest(n119_path)
        n119_result=json.loads(n119_path.read_text())
        assert n119_result["status"]=="VERIFIED_RECEIVED_NATIVE119_THREE_DATA_ONLY"
        assert n119_result["base_provider_count"]==119 and n119_result["extra_provider_count"]==3
        assert n119_result["provider_count"]==122 and n119_result["source_object_files"]==6
        assert n119_result["selected_member_count"]==24
        assert n119_result["original_artifact_requests"]==n119_result["accepted_proof_processes"]==n119_result["native_processes"]==n119_result["ref_mutations"]==0
        assert n119_result["canonical_keys_created"]==n119_result["trace_files_created"]==0
        assert set(n119_result["providers"])==set(EXPECTED_NATIVE119_THREE_MODULES)
        assert self.bound["history122_provider_union_sha256"]==digest(HERE/"PROVIDER_UNION122.json")
        assert self.bound["received_task16_provider_count"]==1
        assert self.bound["received_task16_restorer_sha256"]==digest(HERE/"restore_received_task16.py")
        assert self.bound["received_task16_plan_sha256"]==digest(HERE/"EXTRA_RECEIVED_TASK16_PLAN.json")
        assert self.bound["received_task16_case_sha256"]=={case:digest(HERE/"received-task16-groups"/case/"CASE.json") for case in EXPECTED_TASK16_CASES}
        t16_path=EVIDENCE/"EXTRA_RECEIVED_TASK16_RESULT.json"
        assert self.bound["received_task16_result_sha256"]==digest(t16_path)
        t16_result=json.loads(t16_path.read_text())
        assert t16_result["status"]=="VERIFIED_RECEIVED_TASK16_DATA_ONLY"
        assert t16_result["base_provider_count"]==122 and t16_result["extra_provider_count"]==1
        assert t16_result["provider_count"]==123 and t16_result["source_object_files"]==2
        assert t16_result["selected_member_count"]==10
        assert t16_result["original_artifact_requests"]==t16_result["accepted_proof_processes"]==t16_result["native_processes"]==t16_result["ref_mutations"]==0
        assert t16_result["canonical_keys_created"]==t16_result["trace_files_created"]==0
        assert set(t16_result["providers"])==set(EXPECTED_TASK16_MODULES)
        assert self.bound["received_task32_provider_count"]==1
        assert self.bound["received_task32_restorer_sha256"]==digest(HERE/"restore_received_task32.py")
        assert self.bound["received_task32_plan_sha256"]==digest(HERE/"EXTRA_RECEIVED_TASK32_PLAN.json")
        assert self.bound["received_task32_case_sha256"]=={case:digest(HERE/"received-task32-groups"/case/"CASE.json") for case in EXPECTED_TASK32_CASES}
        t32_path=EVIDENCE/"EXTRA_RECEIVED_TASK32_RESULT.json"
        assert self.bound["received_task32_result_sha256"]==digest(t32_path)
        t32_result=json.loads(t32_path.read_text())
        assert t32_result["status"]=="VERIFIED_RECEIVED_TASK32_DATA_ONLY"
        assert t32_result["base_provider_count"]==123 and t32_result["extra_provider_count"]==1
        assert t32_result["provider_count"]==124 and t32_result["source_object_files"]==2
        assert t32_result["selected_member_count"]==10
        assert t32_result["original_artifact_requests"]==t32_result["accepted_proof_processes"]==t32_result["native_processes"]==t32_result["ref_mutations"]==0
        assert t32_result["canonical_keys_created"]==t32_result["trace_files_created"]==0
        assert set(t32_result["providers"])==set(EXPECTED_TASK32_MODULES)
        assert self.bound["history124_provider_union_sha256"]==digest(HERE/"PROVIDER_UNION124.json")
        assert self.bound["received_task19_task26_provider_count"]==2
        assert self.bound["received_task19_task26_restorer_sha256"]==digest(HERE/"restore_received_task19_task26.py")
        assert self.bound["received_task19_task26_plan_sha256"]==digest(HERE/"EXTRA_RECEIVED_TASK19_TASK26_PLAN.json")
        assert self.bound["received_task19_task26_case_sha256"]=={case:digest(HERE/"received-task19-task26-groups"/case/"CASE.json") for case in EXPECTED_TASK19_TASK26_CASES}
        t1926_path=EVIDENCE/"EXTRA_RECEIVED_TASK19_TASK26_RESULT.json"
        assert self.bound["received_task19_task26_result_sha256"]==digest(t1926_path)
        t1926_result=json.loads(t1926_path.read_text())
        assert t1926_result["status"]=="VERIFIED_RECEIVED_TASK19_TASK26_DATA_ONLY"
        assert t1926_result["base_provider_count"]==124 and t1926_result["extra_provider_count"]==2
        assert t1926_result["provider_count"]==126 and t1926_result["source_object_files"]==4
        assert t1926_result["selected_member_count"]==17
        assert t1926_result["original_artifact_requests"]==t1926_result["accepted_proof_processes"]==t1926_result["native_processes"]==t1926_result["ref_mutations"]==0
        assert t1926_result["canonical_keys_created"]==t1926_result["trace_files_created"]==0
        assert set(t1926_result["providers"])==set(EXPECTED_TASK19_TASK26_MODULES)
        assert self.bound["task19_task26_transport_exception_sha256"]==digest(HERE/"TASK19_TASK26_TRANSPORT_EXCEPTION.json")
        assert t1926_result["historical_prior_archive_tool_requests"]==t1926_result["historical_receiver_archive_requests"]==1
        assert t1926_result["historical_combined_archive_transfers"]==2
        assert self.bound["history126_provider_union_sha256"]==digest(HERE/"PROVIDER_UNION126.json")
        assert self.bound["received_fourth_four_three_provider_count"]==3
        assert self.bound["received_fourth_four_three_restorer_sha256"]==digest(HERE/"restore_received_fourth_four_three.py")
        assert self.bound["received_fourth_four_three_plan_sha256"]==digest(HERE/"EXTRA_RECEIVED_FOURTH_FOUR_THREE_PLAN.json")
        assert self.bound["received_fourth_four_three_case_sha256"]=={case:digest(HERE/"received-fourth-four-groups"/case/"CASE.json") for case in EXPECTED_FOURTH_FOUR_THREE_CASES}
        f4_path=EVIDENCE/"EXTRA_RECEIVED_FOURTH_FOUR_THREE_RESULT.json"
        assert self.bound["received_fourth_four_three_result_sha256"]==digest(f4_path)
        f4_result=json.loads(f4_path.read_text())
        assert f4_result["status"]=="VERIFIED_RECEIVED_FOURTH_FOUR_THREE_DATA_ONLY"
        assert f4_result["base_provider_count"]==126 and f4_result["extra_provider_count"]==3
        assert f4_result["provider_count"]==129 and f4_result["source_object_files"]==6
        assert f4_result["selected_member_count"]==24
        assert f4_result["original_artifact_requests"]==f4_result["accepted_proof_processes"]==f4_result["native_processes"]==f4_result["ref_mutations"]==0
        assert f4_result["canonical_keys_created"]==f4_result["trace_files_created"]==0
        assert set(f4_result["providers"])==set(EXPECTED_FOURTH_FOUR_THREE_MODULES)
        assert self.bound["history129_provider_union_sha256"]==digest(HERE/"PROVIDER_UNION129.json")
        assert self.bound["received_upper_fourth_three_provider_count"]==3
        assert self.bound["received_upper_fourth_three_restorer_sha256"]==digest(HERE/"restore_received_upper_fourth_three.py")
        assert self.bound["received_upper_fourth_three_plan_sha256"]==digest(HERE/"EXTRA_RECEIVED_UPPER_FOURTH_THREE_PLAN.json")
        assert self.bound["received_upper_fourth_three_case_sha256"]=={case:digest(HERE/"received-upper-fourth-groups"/case/"CASE.json") for case in EXPECTED_UPPER_FOURTH_THREE_CASES}
        uf_path=EVIDENCE/"EXTRA_RECEIVED_UPPER_FOURTH_THREE_RESULT.json"
        assert self.bound["received_upper_fourth_three_result_sha256"]==digest(uf_path)
        uf_result=json.loads(uf_path.read_text())
        assert uf_result["status"]=="VERIFIED_RECEIVED_UPPER_FOURTH_THREE_DATA_ONLY"
        assert uf_result["base_provider_count"]==129 and uf_result["extra_provider_count"]==3
        assert uf_result["provider_count"]==132 and uf_result["source_object_files"]==6
        assert uf_result["selected_member_count"]==24
        assert uf_result["original_artifact_requests"]==uf_result["accepted_proof_processes"]==uf_result["native_processes"]==uf_result["ref_mutations"]==0
        assert uf_result["canonical_keys_created"]==uf_result["trace_files_created"]==0
        assert set(uf_result["providers"])==set(EXPECTED_UPPER_FOURTH_THREE_MODULES)
        assert self.bound["history132_provider_union_sha256"]==digest(HERE/"PROVIDER_UNION132.json")
        assert self.bound["received_zero_arm_incoming_provider_count"]==1
        assert self.bound["received_zero_arm_incoming_restorer_sha256"]==digest(HERE/"restore_received_zero_arm_incoming.py")
        assert self.bound["received_zero_arm_incoming_plan_sha256"]==digest(HERE/"EXTRA_RECEIVED_ZERO_ARM_INCOMING_PLAN.json")
        assert self.bound["received_zero_arm_incoming_case_sha256"]=={case:digest(HERE/"received-zero-arm-incoming-groups"/case/"CASE.json") for case in EXPECTED_ZERO_ARM_INCOMING_CASES}
        zi_path=EVIDENCE/"EXTRA_RECEIVED_ZERO_ARM_INCOMING_RESULT.json"
        assert self.bound["received_zero_arm_incoming_result_sha256"]==digest(zi_path)
        zi_result=json.loads(zi_path.read_text())
        assert zi_result["status"]=="VERIFIED_RECEIVED_ZERO_ARM_INCOMING_DATA_ONLY"
        assert zi_result["base_provider_count"]==132 and zi_result["extra_provider_count"]==1
        assert zi_result["provider_count"]==133 and zi_result["source_object_files"]==2
        assert zi_result["selected_member_count"]==10
        assert zi_result["original_artifact_requests"]==zi_result["accepted_proof_processes"]==zi_result["native_processes"]==zi_result["ref_mutations"]==0
        assert zi_result["canonical_keys_created"]==zi_result["trace_files_created"]==0
        assert set(zi_result["providers"])==set(EXPECTED_ZERO_ARM_INCOMING_MODULES)
        assert self.bound["history133_provider_union_sha256"]==digest(HERE/"PROVIDER_UNION133.json")
        assert self.bound["received_return_frontier_five_provider_count"]==5
        assert self.bound["received_return_frontier_five_restorer_sha256"]==digest(HERE/"restore_received_return_frontier_five.py")
        assert self.bound["received_return_frontier_five_plan_sha256"]==digest(HERE/"EXTRA_RECEIVED_RETURN_FRONTIER_FIVE_PLAN.json")
        assert self.bound["received_return_frontier_five_case_sha256"]=={case:digest(HERE/"received-return-frontier-five-groups"/case/"CASE.json") for case in EXPECTED_RETURN_FRONTIER_FIVE_CASES}
        rf5_path=EVIDENCE/"EXTRA_RECEIVED_RETURN_FRONTIER_FIVE_RESULT.json"
        assert self.bound["received_return_frontier_five_result_sha256"]==digest(rf5_path)
        rf5_result=json.loads(rf5_path.read_text())
        assert rf5_result["status"]=="VERIFIED_RECEIVED_RETURN_FRONTIER_FIVE_DATA_ONLY"
        assert rf5_result["base_provider_count"]==133 and rf5_result["extra_provider_count"]==5
        assert rf5_result["provider_count"]==138 and rf5_result["source_object_files"]==10
        assert rf5_result["selected_member_count"]==38
        assert rf5_result["original_artifact_requests"]==rf5_result["accepted_proof_processes"]==rf5_result["native_processes"]==rf5_result["ref_mutations"]==0
        assert rf5_result["canonical_keys_created"]==rf5_result["trace_files_created"]==0
        assert set(rf5_result["providers"])==set(EXPECTED_RETURN_FRONTIER_FIVE_MODULES)
        assert self.bound["history138_provider_union_sha256"]==digest(HERE/"PROVIDER_UNION138.json")
        assert self.bound["received_task33_provider_count"]==1
        assert self.bound["received_task33_restorer_sha256"]==digest(HERE/"restore_received_task33.py")
        assert self.bound["received_task33_plan_sha256"]==digest(HERE/"EXTRA_RECEIVED_TASK33_PLAN.json")
        assert self.bound["received_task33_case_sha256"]=={case:digest(HERE/"received-task33-groups"/case/"CASE.json") for case in EXPECTED_TASK33_CASES}
        t33_path=EVIDENCE/"EXTRA_RECEIVED_TASK33_RESULT.json"
        assert self.bound["received_task33_result_sha256"]==digest(t33_path)
        t33_result=json.loads(t33_path.read_text())
        assert t33_result["status"]=="VERIFIED_RECEIVED_TASK33_DATA_ONLY"
        assert t33_result["base_provider_count"]==138 and t33_result["extra_provider_count"]==1
        assert t33_result["provider_count"]==139 and t33_result["source_object_files"]==2
        assert t33_result["selected_member_count"]==10
        assert t33_result["original_artifact_requests"]==t33_result["accepted_proof_processes"]==t33_result["native_processes"]==t33_result["ref_mutations"]==0
        assert t33_result["canonical_keys_created"]==t33_result["trace_files_created"]==0
        assert set(t33_result["providers"])==set(EXPECTED_TASK33_MODULES)
        assert self.bound["received_task33_context_subset_sha256"]==digest(HERE/"TASK33_CONTEXT_SUBSET.json")
        assert self.bound["history139_provider_union_sha256"]==digest(HERE/"PROVIDER_UNION139.json")
        assert self.bound["received_task51_high_family_provider_count"]==2
        assert self.bound["received_task51_high_family_restorer_sha256"]==digest(HERE/"restore_received_task51_high_family.py")
        assert self.bound["received_task51_high_family_plan_sha256"]==digest(HERE/"EXTRA_RECEIVED_TASK51_HIGH_FAMILY_PLAN.json")
        assert self.bound["received_task51_high_family_case_sha256"]=={case:digest(HERE/"received-task51-high-family-groups"/case/"CASE.json") for case in EXPECTED_TASK51_HIGH_FAMILY_CASES}
        pair_path=EVIDENCE/"EXTRA_RECEIVED_TASK51_HIGH_FAMILY_RESULT.json"
        assert self.bound["received_task51_high_family_result_sha256"]==digest(pair_path)
        pair_result=json.loads(pair_path.read_text())
        assert pair_result["status"]=="VERIFIED_RECEIVED_TASK51_HIGH_FAMILY_DATA_ONLY"
        assert pair_result["base_provider_count"]==139 and pair_result["extra_provider_count"]==2
        assert pair_result["provider_count"]==141 and pair_result["source_object_files"]==4
        assert pair_result["selected_member_count"]==17
        assert pair_result["original_artifact_requests"]==pair_result["accepted_proof_processes"]==pair_result["native_processes"]==pair_result["ref_mutations"]==0
        assert pair_result["canonical_keys_created"]==pair_result["trace_files_created"]==0
        assert set(pair_result["providers"])==set(EXPECTED_TASK51_HIGH_FAMILY_MODULES)
        assert self.bound["history141_provider_union_sha256"]==digest(HERE/"PROVIDER_UNION141.json")
        assert self.bound["history147_provider_union_sha256"]==digest(HERE/"PROVIDER_UNION147.json")
        assert self.bound["selected_history_seven_provider_count"]==7
        assert self.bound["selected_history_seven_restorer_sha256"]==digest(HERE/"restore_selected_history_seven.py")
        assert self.bound["selected_history_seven_plan_sha256"]==digest(HERE/"SELECTED_HISTORY_SEVEN_PLAN.json")
        assert self.bound["selected_history_six_plan_sha256"]==digest(HERE/"EXTRA_RECEIVED_SELECTED_HISTORY_SIX_PLAN.json")
        assert self.bound["selected_history_six_case_sha256"]==digest(HERE/"received-selected-history-six-groups/run-52449463788/CASE.json")
        seven_path=EVIDENCE/"EXTRA_SELECTED_HISTORY_SEVEN_RESULT.json"
        assert self.bound["selected_history_seven_result_sha256"]==digest(seven_path)
        seven_result=json.loads(seven_path.read_text())
        assert seven_result["status"]=="VERIFIED_RECEIVED_SELECTED_HISTORY_SEVEN_DATA_ONLY"
        assert seven_result["base_provider_count"]==141 and seven_result["extra_provider_count"]==7
        assert seven_result["provider_count"]==148 and seven_result["source_object_files"]==14
        assert seven_result["selected_member_count"]==55 and seven_result["selected_member_bytes"]==15768213
        for key in ("original_artifact_requests","original_endpoint_requests","accepted_proof_processes","native_processes","canonical_keys_created","trace_files_created","ref_mutations"):
            assert seven_result[key]==0
        assert set(seven_result["providers"])==set(EXPECTED_SELECTED_HISTORY_SEVEN_MODULES)
        final_union=json.loads((HERE/"PROVIDER_UNION148.json").read_text())
        by_final={row["module"]:row for row in final_union["providers"]}
        assert len(by_final)==148 and final_union["order"]==EXPECTED_OLD_MODULES
        for module,item in existing3_result["providers"].items():
            assert item["accepted_key"]==by_final[module]["accepted_key"]
            assert item["acceptance_kind"]==by_final[module]["acceptance_kind"]
        for result in (restored_result,extra_result,existing_git4_result,received_git6_result,history6_result,retained94,received174_result,existing3_result,native8_result,w11_result,sf_result,n119_result,t16_result,t32_result,t1926_result,f4_result,uf_result,zi_result,rf5_result,t33_result,pair_result,seven_result):
            for module,item in result["providers"].items():
                for role in ("source","object"):
                    assert item[role]==self.bound["dependencies"][module][role]
        self.lean=self.bound["toolchain"]["lean"]["path"]
        self.checker=self.bound["toolchain"]["checker"]["path"]
        self.env={"LEAN_PATH":str(CONTEXT),"LEAN_SYSROOT":str(Path(self.lean).parent.parent),
            "PATH":str(Path(self.lean).parent)+os.pathsep+os.defpath,
            "LC_ALL":"C","LEAN_NUM_THREADS":"1","KERNEL_REPLAY_JOBS":"1","KERNEL_REPLAY_BATCH_SIZE":"1",
            "TMPDIR":str(TEMP)}
        if os.environ.get("RUNNER_TRACKING_ID"):
            self.env["RUNNER_TRACKING_ID"]=os.environ["RUNNER_TRACKING_ID"]
        self.produced={}
        self.accepted={}
        self.receipts=[]
        self.started=time.monotonic()
        self.require_integrity()
        assert all(not (CONTEXT/module_path(m,".olean")).exists() for m in EXPECTED_MODULES)

    def sources(self):
        return {t["module"]:digest(CONTEXT/module_path(t["module"],".lean")) for t in self.scope["targets"]}

    def objects(self):
        result={}
        for module in EXPECTED_MODULES:
            path=CONTEXT/module_path(module,".olean")
            result[module]=file_binding(path) if path.is_file() else None
        return result

    def require_integrity(self):
        for entry in self.bound["dependencies"].values():
            for role in ("source","object"):
                check(CONTEXT/relative(entry[role+"_relative_path"]),
                      entry[role]["sha256"],entry[role]["bytes"])
        for item in self.bound["toolchain"].values(): check(item["path"],item["sha256"])
        for item in self.bound["standard_imports"]: check(item["path"],item["sha256"])
        for target in self.scope["targets"]:
            check(CONTEXT/module_path(target["module"],".lean"),target["source_sha256"],target["source_bytes"])
        for index,target in enumerate(self.scope["targets"],1):
            check(CONTEXT/("ImportedAudit"+str(index)+".lean"),target["audit_sha256"],target["audit_bytes"])
        for module,pin in self.produced.items():
            check(CONTEXT/module_path(module,".olean"),pin["sha256"],pin["bytes"])
        assert not list(CONTEXT.rglob("*.trace"))
        assert not list(CONTEXT.rglob("kernel-replay-ok.json"))

    def direct_dependencies(self,target):
        result={}
        for module in target["imports"]:
            if module=="Std":
                originals=[item for item in self.bound["standard_imports"] if item["module"]=="Std"]
                assert len(originals)==1
                item=originals[0]
                path=Path(self.lean).parent.parent/"lib/lean"/module_path("Std",".olean")
                assert item["path"]==str(path)
                assert item["sha256"]=="7d3771da25b893da62564bf8198487ff28f01af5cbd410be88d493a4921b2bb1"
                check(path,item["sha256"])
                result[module]=file_binding(path)
                continue
            if module in self.bound["dependencies"]:
                result[module]=self.bound["dependencies"][module]["object"]
            else:
                assert module in self.accepted, "new import has not completed its own expanded audit"
                result[module]=self.produced[module]
            check(CONTEXT/module_path(module,".olean"),result[module]["sha256"],result[module]["bytes"])
        return result

    def stage(self,index,kind,target):
        native_limits()
        self.require_integrity()
        module=target["module"]
        if kind=="compile":
            assert module not in self.produced
            assert not (CONTEXT/module_path(module,".olean")).exists()
            command=[self.lean,*FLAGS,"-o",str(module_path(module,".olean")),str(module_path(module,".lean"))]
        elif kind=="replay":
            assert module in self.produced
            command=[self.checker,"-v",module]
        else:
            assert kind=="audit" and module in self.produced
            command=[self.lean,*FLAGS,"ImportedAudit"+str(index)+".lean"]
        remaining=BUDGET-(time.monotonic()-self.started)
        assert remaining>0, "aggregate native wall budget exhausted"
        name=str(index).zfill(2)+"-"+kind
        before_source=self.sources()
        before_object=self.objects()
        direct=self.direct_dependencies(target)
        log=EVIDENCE/"logs"/(name+".log")
        log.parent.mkdir(parents=True,exist_ok=True)
        record("stages/"+name+".started.json",{"command":command,"cwd":str(CONTEXT),
            "environment":self.env,"module":module,"kind":kind,"started_at_epoch":time.time(),
            "timeout_seconds":remaining,"source_sha256":target["source_sha256"],
            "source_hashes_before":before_source,"object_hashes_before":before_object,
            "direct_dependency_bindings":direct})
        process=None;timed=False;interrupted=False;failure=None;rc=None
        t=time.monotonic()
        previous={}
        def kill_group():
            if process is not None and process.poll() is None:
                try: os.killpg(process.pid,signal.SIGKILL)
                except ProcessLookupError: pass
        def interrupt(signum,frame):
            nonlocal interrupted
            interrupted=True;kill_group()
            raise RuntimeError(name+" interrupted by signal "+str(signum))
        try:
            with log.open("xb") as output:
                process=subprocess.Popen(command,cwd=CONTEXT,env=self.env,stdout=output,
                    stderr=subprocess.STDOUT,start_new_session=True,preexec_fn=child_limits)
                previous={sig:signal.getsignal(sig) for sig in (signal.SIGTERM,signal.SIGINT)}
                for sig in previous: signal.signal(sig,interrupt)
                try:
                    process.wait(timeout=remaining)
                except subprocess.TimeoutExpired:
                    timed=True;kill_group();process.wait()
                except BaseException:
                    kill_group();process.wait();raise
                finally:
                    rc=process.returncode
                    output.flush()
        except BaseException as error:
            failure=type(error).__name__+": "+str(error)
        finally:
            kill_group()
            if process is not None: process.wait();rc=process.returncode
            for sig,handler in previous.items(): signal.signal(sig,handler)
        raw=log.read_text(errors="replace") if log.exists() else ""
        warning=bool(re.search(r"(?im)\bwarning\s*:|declaration uses ['\"]sorry",raw))
        after_source=None;after_object=None
        try:
            self.require_integrity()
            after_source=self.sources();after_object=self.objects()
            assert after_source==before_source
            for other in EXPECTED_MODULES:
                if kind!="compile" or other!=module:
                    assert after_object[other]==before_object[other], "object changed outside its single compile stage"
            if kind=="compile":
                assert after_object[module] is not None
            else:
                assert after_object==before_object, "same-object replay/audit changed an object"
        except BaseException as error:
            failure=(failure+"; " if failure else "")+"integrity: "+type(error).__name__+": "+str(error)
        passed=rc==0 and not timed and not interrupted and failure is None and not warning
        receipt={"status":"PASS" if passed else "FAILED","module":module,"kind":kind,
            "command":command,"cwd":str(CONTEXT),"environment":self.env,"returncode":rc,
            "timed_out":timed,"interrupted":interrupted,"failure":failure,"warning_seen":warning,
            "elapsed_seconds":time.monotonic()-t,"aggregate_wall_seconds":time.monotonic()-self.started,
            "source_hashes_before":before_source,"source_hashes_after":after_source,
            "object_hashes_before":before_object,"object_hashes_after":after_object,
            "dependency_context_sha256":digest(EVIDENCE/"dependency-context.json"),
            "direct_dependency_bindings":direct,"log_sha256":digest(log) if log.exists() else None,
            "cpu_affinity":sorted(os.sched_getaffinity(0)),"address_space_limit_bytes":CAP}
        record("stages/"+name+".json",receipt)
        self.receipts.append({"name":name,"sha256":digest(EVIDENCE/"stages"/(name+".json")),"status":receipt["status"]})
        print(raw,flush=True)
        print("R95_HEAD117_STAGE "+json.dumps({"name":name,**receipt}),flush=True)
        assert passed, name+" failed; actual evidence retained"
        if kind=="compile":
            self.produced[module]=after_object[module]
        return raw

    def execute(self):
        for index,target in enumerate(self.scope["targets"],1):
            compiled=self.stage(index,"compile",target)
            compile_axioms=observed_axioms(compiled)
            assert set(compile_axioms)==set(target["endpoints"])
            self.stage(index,"replay",target)
            audited=self.stage(index,"audit",target)
            audit_axioms=observed_axioms(audited)
            assert set(audit_axioms)==set(target["endpoints"])
            assert audit_axioms==compile_axioms
            module=target["module"]
            self.require_integrity()
            accepted={"status":"STANDALONE_ACCEPTED_MODULE","module":module,
                "source_commit":git("rev-parse","HEAD").decode().strip(),
                "original_source_packet_commit":self.scope["source_commit"],
                "source_sha256":target["source_sha256"],"source_bytes":target["source_bytes"],
                "object":self.produced[module],"trace":None,"canonical_replay_key":None,
                "endpoints":target["endpoints"],"explicit_imported_types":len(target["endpoints"]),
                "observed_axioms":audit_axioms,"stage_receipts":self.receipts[-3:],
                "dependency_context_sha256":digest(EVIDENCE/"dependency-context.json"),
                "checker":self.bound["toolchain"]["checker"],
                "old_module_builds":0,"old_module_replays":0,"old_mathematical_credit":0,
                "canonical_verifier_invoked":False,"ledger_written":False}
            record("accepted-modules/"+module+".json",accepted)
            self.accepted[module]=accepted
            print("R95_HEAD117_MODULE_ACCEPTED "+json.dumps(accepted),flush=True)
        self.require_integrity()
        assert len(self.receipts)==27 and len(self.accepted)==9
        assert set(self.accepted)==set(EXPECTED_MODULES)
        assert [e for t in self.scope["targets"] for e in t["endpoints"]]==EXPECTED_ENDPOINTS
        preflight()
        record("accepted-targets.json",{"status":"STANDALONE_ACCEPTED_ALL_TARGETS",
            "mode":"standalone-strict-compile-official-same-object-replay-expanded-type-and-axiom-audit",
            "source_commit":git("rev-parse","HEAD").decode().strip(),
            "original_source_packet_commit":self.scope["source_commit"],
            "modules":self.accepted,"endpoint_count":22,"explicit_imported_types":22,
            "strict_compilations":9,"official_same_object_replays":9,"native_processes":27,
            "old_source_object_files_unchanged":296,"old_module_builds":0,"old_module_replays":0,
            "old_mathematical_credit":0,"new_tool_builds":0,"canonical_verifier_invoked":False,
            "canonical_replay_ledger_used":False,"new_trace_files":0,"new_ledger_entries":0,
            "scope_sha256":digest(SCOPE),"dependency_context_sha256":digest(EVIDENCE/"dependency-context.json"),
            "aggregate_wall_seconds":time.monotonic()-self.started})

def execute():
    scope=preflight()
    native_limits()
    record("native-attempt-started.json",{"head":git("rev-parse","HEAD").decode().strip(),
        "started_at_epoch":time.time(),"scope_sha256":digest(SCOPE),"mode":"standalone"})
    gate=NativeGate(scope)
    status="FAILED"
    try:
        gate.execute()
        status="STANDALONE_ACCEPTED_ALL_TARGETS"
    finally:
        record("native-attempt-result.json",{"status":status,"receipts":gate.receipts,
            "completed_modules":list(gate.accepted),"produced_objects":gate.produced,
            "native_stage_count":len(gate.receipts),"mode":"standalone",
            "aggregate_wall_seconds":time.monotonic()-gate.started})

def collect():
    scope=load_scope(armed=False)
    EVIDENCE.mkdir(parents=True,exist_ok=True)
    for target in scope["targets"]:
        for role in ("source","audit"):
            path=ROOT/target[role+"_path"]
            if path.is_file():
                put(EVIDENCE/"original-target-inputs"/target["module"]/(role+".lean.txt"),path.read_bytes())
        for suffix in (".lean",".olean",".ilean",".trace"):
            rel=module_path(target["module"],suffix)
            path=CONTEXT/rel
            if path.is_file(): put(EVIDENCE/"actual-target-files"/rel,path.read_bytes())
    for index in range(1,len(scope["targets"])+1):
        path=CONTEXT/("ImportedAudit"+str(index)+".lean")
        if path.is_file(): put(EVIDENCE/"actual-imported-audits"/(path.name+".txt"),path.read_bytes())
    for name in CONTROL_FILES:
        path=HERE/name
        if path.is_file(): put(EVIDENCE/"controls"/name,path.read_bytes())
    if CONTEXT.is_dir():
        record("actual-context-inventory.json",{
            "files":{str(p.relative_to(CONTEXT)):file_binding(p) for p in sorted(CONTEXT.rglob("*")) if p.is_file()},
            "context_artifact_name":"serotine95-affine-nine-consumers-context-"+os.environ.get("GITHUB_RUN_ID","unknown")+"-"+os.environ.get("GITHUB_RUN_ATTEMPT","unknown"),
            "original_dependency_native_calls":0})
    for name in ("runtime_manifest.json",):
        path=WORK/name
        if path.is_file(): put(EVIDENCE/"actual-provider-files"/name,path.read_bytes())
    for name in ("r95-affine-nine-consumers-preflight.log","r95-affine-nine-consumers-preparation.log","r95-affine-nine-consumers-native.log"):
        path=TEMP/name
        if path.is_file(): put(EVIDENCE/"workflow-logs"/name,path.read_bytes())
    current={"source_commit":git("rev-parse","HEAD").decode().strip(),
        "github_run_id":os.environ.get("GITHUB_RUN_ID"),"github_run_attempt":os.environ.get("GITHUB_RUN_ATTEMPT"),
        "github_job":os.environ.get("GITHUB_JOB"),"mode":"standalone",
        "full_cohort_acceptance_present":(EVIDENCE/"accepted-targets.json").is_file(),
        "canonical_verifier_invoked":False,"canonical_ledger_written":False}
    record("actual-run-identity.json",current)
    files={str(p.relative_to(EVIDENCE)):file_binding(p) for p in sorted(EVIDENCE.rglob("*"))
           if p.is_file() and p!=EVIDENCE/"artifact-bindings.json"}
    record("artifact-bindings.json",{"head":current["source_commit"],"base":scope.get("activation_base"),
        "mode":"standalone","files":files})
    bundle=TEMP/"r95-affine-nine-consumers-evidence.tar.gz"
    with tarfile.open(bundle,"w:gz") as tar:
        for path in sorted(EVIDENCE.rglob("*")):
            if path.is_file(): tar.add(path,arcname=str(path.relative_to(EVIDENCE)),recursive=False)
    raw=bundle.read_bytes()
    print("R95_HEAD117_BUNDLE "+json.dumps({"bytes":len(raw),"sha256":sha(raw),"mode":"standalone"}),flush=True)

def main():
    assert len(sys.argv)==2
    command=sys.argv[1]
    commands={"preflight":preflight,"prepare":prepare,"execute":execute,"collect":collect}
    assert command in commands
    try:
        commands[command]()
    except BaseException as error:
        if command!="collect":
            record("phase-"+command+"-failure.json",{"status":"FAILED","phase":command,
                "type":type(error).__name__,"message":str(error),"epoch":time.time(),
                "source_commit":git("rev-parse","HEAD").decode().strip(),
                "canonical_verifier_invoked":False})
        raise

if __name__=="__main__":
    main()
