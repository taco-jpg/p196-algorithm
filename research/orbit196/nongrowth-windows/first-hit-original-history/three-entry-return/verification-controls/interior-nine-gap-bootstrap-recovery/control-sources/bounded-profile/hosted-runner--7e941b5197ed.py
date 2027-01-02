#!/usr/bin/env python3
"""Inactive fresh Interior/SourceNineFourthGap profile; two original charges retained. Fresh authorization required."""
import argparse
import base64
import gzip
import zipfile
import io
import hashlib
import json
import os
import re
import resource
import signal
import stat
import subprocess
import sys
import tarfile
import time
import traceback
import email.utils
import urllib.error
import urllib.request
import urllib.parse
from decimal import Decimal
from pathlib import Path, PurePosixPath

REPOSITORY = "taco-jpg/p196-algorithm"
BRANCH = "main"
PACKET = "research/checkpoints/actual196-interior-source-nine-gap-bootstrap-recovery/bounded-profile"
PHYSICAL_CUSTODY = (392341, "2a892e7f4d6985dcf8b425d708ed4ff225a9f0e0e91e8b4881d790cf99645616")
PHYSICAL_CUSTODY_GIT = "e15017ac194239ded34eb937155d4d00ff3daecf"
SELECTED_PROVIDERS = ["P196.Foundations.LychrelDigitSums","P196.Agent104P620Witness.PrefixInverse","P196.Agent104P620Witness.ActualPrefix","P196.Agent104P620Witness.PrefixCertificate","P196.Agent104P620Witness.LongRowsBase","P196.Agent104P620Witness.FastInverse","P196.Agent104P620Witness.FastRowsBase","P196.Agent104P620Witness.PalindromeBridge","P196.Agent104P620Witness.ShortBoundary","P196.Agent104P620Witness.Agent124PrefixK","P196.Agent117P2641.Agent124PrefixR","P196.Agent117P2641.Agent124LeadOne","P196.Agent117P2641.Agent124PrefixL","P196.Agent117P2641.Agent124FastPred","P196.Agent117P2641.Agent124CodeCert","P196.Agent124ForwardInvariant.Agent124Forward","P196.Direct196Overflow.Finite110","P196.Direct196Overflow.ZeroGapA","P196.Direct196Overflow.ZeroGapB","P196.Direct196Overflow.ZeroGapBActual","P196.Direct196Overflow.ZeroGapAActual","P196.Direct196Overflow.ZeroGapBWhole","P196.Direct196Overflow.ZeroGapAWhole","P196.Direct196Overflow.ZeroGapAImageWidth","P196.Agent124ForwardInvariant.A124W3Data000","P196.Agent124ForwardInvariant.A124W3Data001","P196.Agent124ForwardInvariant.A124W3Tree","P196.Agent124ForwardInvariant.A124W3Fwd000","P196.Agent124ForwardInvariant.A124W3Fwd001","P196.Agent124ForwardInvariant.A124W3Fwd002","P196.Agent124ForwardInvariant.A124W3Fwd003","P196.Agent124ForwardInvariant.A124W3Branch","P196.Agent124ForwardInvariant.A124W3Final","P196.Direct196Overflow.ForwardPrefix","P196.Direct196Overflow.Prefix11011","P196.Direct196Overflow.Prefix1011Fifth","P196.Direct196Overflow.Boundary","P196.Direct196Overflow.Prefix10101SixthData","P196.Direct196Overflow.Prefix10101SixthRows0","P196.Direct196Overflow.Prefix10101SixthRows1","P196.Direct196Overflow.Prefix10101SixthRows2","P196.Direct196Overflow.Prefix10101SixthRows3","P196.Direct196Overflow.Prefix10101SixthShort","P196.Direct196Overflow.Prefix10101Sixth","P196.Direct196Overflow.Prefix1100Sixth","P196.Direct196Overflow.DigitBoundary","P196.Direct196Overflow.SixthBoundary","P196.Direct196Overflow.Prefix101001SeventhData","P196.Direct196Overflow.Prefix101001SeventhRows0","P196.Direct196Overflow.Prefix101001SeventhRows1","P196.Direct196Overflow.Prefix101001SeventhRows2","P196.Direct196Overflow.Prefix101001SeventhRows3","P196.Direct196Overflow.Prefix101001SeventhRows4","P196.Direct196Overflow.Prefix101001SeventhRows5","P196.Direct196Overflow.Prefix101001SeventhRows6","P196.Direct196Overflow.Prefix101001SeventhRows7","P196.Direct196Overflow.Prefix101001SeventhRows8","P196.Direct196Overflow.Prefix101001SeventhRows9","P196.Direct196Overflow.Prefix101001SeventhRows10","P196.Direct196Overflow.Prefix101001SeventhRows11","P196.Direct196Overflow.Prefix101001SeventhRows12","P196.Direct196Overflow.Prefix101001SeventhRows13","P196.Direct196Overflow.Prefix101001SeventhRows14","P196.Direct196Overflow.Prefix101001SeventhRows15","P196.Direct196Overflow.Prefix101001SeventhShortBase","P196.Direct196Overflow.Prefix101001SeventhShortSlices0","P196.Direct196Overflow.Prefix101001SeventhShortSlices1","P196.Direct196Overflow.Prefix101001SeventhShortSlices2","P196.Direct196Overflow.Prefix101001SeventhShortSlices3","P196.Direct196Overflow.Prefix101001SeventhShortSlices4","P196.Direct196Overflow.Prefix101001SeventhShortSlices5","P196.Direct196Overflow.Prefix101001SeventhShortSlices6","P196.Direct196Overflow.Prefix101001SeventhShortSlices7","P196.Direct196Overflow.Prefix101001SeventhShortSlices8","P196.Direct196Overflow.Prefix101001SeventhShortSlices9","P196.Direct196Overflow.Prefix101001SeventhShort","P196.Direct196Overflow.Prefix101001Seventh","P196.Direct196Overflow.SeventhBoundary","P196.Direct196Overflow.ZeroGapCoverage","P196.Direct196Overflow.ZeroGap196","P196.Direct196Overflow.ZeroGapBImageWidth","P196.Direct196Overflow.ZeroGap196Strong","P196.Direct196Overflow.ZeroGapBSecond","P196.Direct196Overflow.ZeroGapBSecondActual","P196.Direct196Overflow.ZeroGapASecond","P196.Direct196Overflow.ZeroGapASecondActual","P196.Direct196Overflow.AOddSourceHistory","P196.Agent107FoldedTransducer.Agent107TransducerDefs","P196.Direct196Overflow.AFourthColumnObstruction","P196.Direct196Overflow.ANongrowthEntry","P196.Foundations.PeriodObstructions","P196.Agent2OverflowFibers.Agent2OverflowActual","P196.Direct196Overflow.AOddSourcePrefix","P196.Direct196Overflow.RegularInverse","P196.Direct196Overflow.ReflectedRun","P196.Direct196Overflow.ZeroGapBValue","P196.Direct196Overflow.ZeroGapAValue","P196.Direct196Overflow.ZeroGapAFull","P196.PaperEvenProfiles.Main","P196.Direct196Overflow.ZeroGapAFirstHit","P196.Direct196Overflow.ZeroGapBFull","P196.Direct196Overflow.ZeroGapANine","P196.Agent107FoldedTransducer.Agent107TransducerPath","P196.Agent107FoldedTransducer.Agent107TransducerOutput","P196.Foundations.ActualWordBridge","P196.Foundations.PrefixSemantics","P196.Foundations.IncomingCarry","P196.Foundations.Agent1RepeatedBlock","P196.Foundations.Agent1RepeatedBlockContext","P196.Foundations.Agent1PeriodicDigits","P196.Foundations.Agent1PeriodicSlices","P196.Foundations.Agent1PeriodicGuard","P196.Foundations.Agent1PeriodicGuardFacts","P196.Foundations.Agent1PeriodicOuterStrip","P196.Foundations.Agent1PeriodicCenterStrip","P196.Foundations.Agent1PeriodicQuotient","P196.Foundations.Agent1PeriodicParity","P196.Foundations.Agent1PeriodicPositivity","P196.Foundations.Agent1PeriodicValidity","P196.Foundations.Agent1PeriodicZeroPeriod","P196.Foundations.Agent1PeriodicZeroNumeric","P196.Drafts.Agent3TwoHistory.InverseFibers","P196.Drafts.Agent3PrefixContraction.PathCounts","P196.Drafts.Agent3TwoHistory.WordBridge","P196.Drafts.Agent3TwoHistory.ActualWords","P196.Drafts.Agent7OddNooverflowFibers.SharpMaximum","P196.Drafts.Agent9NooverflowHorizon.Agent9HorizonDefinitions","P196.Drafts.Agent9NooverflowHorizon.Agent9HorizonCounts","P196.Direct196Overflow.RegularFullOddOverflow","P196.Direct196Overflow.ReflectedANine","P196.Direct196Overflow.ReflectedANineActual","P196.Direct196Overflow.RegularQuotient","P196.Direct196Overflow.RegularPrefixGuard","P196.Direct196Overflow.ReflectedANineGuarded","P196.Direct196Overflow.ReflectedANineEntrance","P196.Direct196Overflow.AOddSourceExclusion","P196.Direct196Overflow.AFirstHitReducedCoverage","P196.Direct196Nongrowth.FirstHitReduction","P196.Agent1PeriodicEighteenReturn.RunAncestry","P196.Drafts.Agent7RunPopulationRenewal.AncestryExtinction","P196.PaperLowCenters.Step","P196.PaperLowCenters.CentralAncestry","P196.PaperLowCenters.Recurrence","P196.PaperLowCenters.Quantitative","P196.Direct196Nongrowth.LastGrowthWindow","P196.Direct196Nongrowth.GlobalFrontier","P196.Direct196Nongrowth.Scalar","P196.Direct196Nongrowth.Profiles","P196.Direct196Nongrowth.Double","P196.Direct196Nongrowth.DoubleProfiles","P196.Direct196Nongrowth.Actual","P196.Direct196Nongrowth.ProfiledFrontier","P196.Direct196Nongrowth.ActualTwo","P196.Direct196Nongrowth.Triple","P196.Direct196Nongrowth.TripleProfiles","P196.Direct196Nongrowth.ActualFour","P196.Direct196Nongrowth.FullProfiledFrontier","P196.Direct196Nongrowth.FourEntry","P196.Drafts.Agent106RunBirths.OverflowBirths","P196.Direct196Nongrowth.OverflowEntryPrefix","P196.Direct196Nongrowth.FourEntryPrefix","P196.Direct196History100.Scalar","P196.Direct196History100.Physical","P196.Direct196History100.Actual","P196.Direct196History100.Criterion","P196Research13.BNonfullSuffixNumeric","P196.Direct196Overflow.BTwoOverflowObstruction","P196Research13.BNonfullSuffix","P196.Direct196Overflow.ZeroGapBThirdActual","P196.Direct196Overflow.BFourthActual","P196.Direct196Overflow.BFifthActual","P196.Direct196Overflow.BTwoOverflowActual","P196.Direct196Overflow.BFullExclusion","P196.Direct196Overflow.FirstHitNonfullCoverage","P196Research13.BNonfullMinimumWidth","P196.Direct196Nongrowth.EntryFrontier","P196.Direct196Nongrowth.FourEntrySecond","P196.Direct196Nongrowth.FourEntryPrevious","P196.Actual196NongrowthAdjacency.Basic","P196.Actual196NongrowthAdjacency.Profiles","P196.Direct196Nongrowth.TripleProduct","P196.Direct196Nongrowth.TripleProductConstraints","P196.Direct196Nongrowth.TripleProductProfiles","P196.Direct196Nongrowth.FourEntryStrong","P196.Direct196Nongrowth.StrongEntryFrontier","P196.Actual196OneGrowthFirstHitNine","P196.Actual196OneGrowthFirstHitWord","P196.Actual196OneGrowthFirstHitPreimage","P196.Actual196OneGrowthFirstHitGrowingZero","P196.Actual196OneGrowthFirstHitGrowingNineProfiles","P196.Actual196OneGrowthFirstHitGrowingWindows","P196.Actual196OneGrowthFirstHitNineEighteen","P196.Actual196OneGrowthFirstHitEighteenNongrowing","P196.Actual196OneGrowthFirstHitNineNinePredecessors","P196.Actual196OneGrowthFirstHitNineZeroExclusion","P196.Direct196Nongrowth.IncomingEntryFrontier","Actual196FirstHitIncomingHeadDispatchCore","Actual196OuterTenTemporalEntryCore","Actual196FirstHitIncomingElevenTemporalCore","Actual196FirstHitElevenReturnSourceSevenCore","P196.Direct196Nongrowth.ThreeEntryIncomingAdjacent"]
MATERIALIZER_PIN = {"bytes":42819,"sha256":"ae3d10ffb89764e4e4e197771edf2d87ed11400345c2ccff50a973e21780764f","git_blob":"a61e2dc2bf3781276493c813fe8c7748dc10d902"}
MATERIALIZER_INPUTS = {"O7_ACQ_RESOURCES.json":{"bytes":227810,"sha256":"b3bab3640fef23aeea058bb9aba3064191cb2c34ad585c680d54c9e40d491e64","git_blob":"6490ab0ca4ce3288bd31905f322c43dee3aa6b0b"},"O7_ACQ_CONTAINERS.json":{"bytes":155612,"sha256":"ba53bc9e220bd2658bcdfbcd9735dcd49dd331b0e318ce2ef4f9777825c5fa39","git_blob":"916b8dae9c3bd73df0ca72a71c860de7cd929304"},"O7_ACQ_RECIPES.json":{"bytes":570526,"sha256":"ac2097fe83532e2fa69cb400bad904f9bda7f01c4ec472ca53acc86ef8875745","git_blob":"7a10fbde84c2f058151fb3aac7ce0283ebca1466"},"O7_ACQ_INLINE_SOURCES.json":{"bytes":433987,"sha256":"9a241a2470484b1dd1ea25ccf53b98da535f89acf66648fbfe8db35b3c6e1ad9","git_blob":"4987586fad7b28f645da69814f9cc0ebd0282a37"},"O7_ACQ_REFERENCE_RESOLUTION.json":{"bytes":99208,"sha256":"040adacdcbc96ee43ac86d5265e1d8c683438f5620c3778c68466db25ba6f6f7","git_blob":"d4f01a9fb0d89fb8dd5400f39088971e349ac0ba"}}
TARGETS = json.loads(r'''[{"module":"P196.Direct196Nongrowth.ThreeEntryElevenReturnInterior","source_pin":[33854,"1cd719f03896bd40c43fd2360d3298dda32556378655c5655ed0ec809d9e9879"],"source_git_sha1":"9ea587722abffa7e0fed7694aa089388f8a2e30e","source_imports":["Actual196FirstHitElevenReturnSourceSevenCore","P196.Direct196Nongrowth.ThreeEntryIncomingAdjacent"],"source_commands":["#print axioms return_rows_interior","#print axioms same_selected_eleven_return_interior","#print axioms first_hit_eleven_return_interior"],"source_queries":[["axioms","Direct196Nongrowth.ThreeEntryElevenReturnInterior.return_rows_interior"],["axioms","Direct196Nongrowth.ThreeEntryElevenReturnInterior.same_selected_eleven_return_interior"],["axioms","Direct196Nongrowth.ThreeEntryElevenReturnInterior.first_hit_eleven_return_interior"]],"source_relative_path":"P196/Direct196Nongrowth/ThreeEntryElevenReturnInterior.lean","source_archive_path":"source/P196.Direct196Nongrowth.ThreeEntryElevenReturnInterior.lean.txt","audit_pin":[75722,"ab516287c872d8a8965646f84c138eaa6cc037224e8ac150234d85e563850aed"],"audit_git_sha1":"3bf7cd56062ee39756fc6a3224881656347e0ae6","audit_imports":["P196.Direct196Nongrowth.ThreeEntryElevenReturnInterior","Lean.PrivateName"],"audit_commands":["#check Direct196Nongrowth.ThreeEntryElevenReturnInterior.ReturnRows","#print axioms Direct196Nongrowth.ThreeEntryElevenReturnInterior.ReturnRows","#check Direct196Nongrowth.ThreeEntryElevenReturnInterior.ReturnInteriorAt","#print axioms Direct196Nongrowth.ThreeEntryElevenReturnInterior.ReturnInteriorAt","#check Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_least_failure","#print axioms Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_least_failure","#check Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_first_nine_exit","#print axioms Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_first_nine_exit","#check Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_nine_prefix_ports","#print axioms Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_nine_prefix_ports","#check Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_low_prefix_carry","#print axioms Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_low_prefix_carry","#check Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_growing_row","#print axioms Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_growing_row","#check Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_source_toggle","#print axioms Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_source_toggle","#check Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_source_nine_prefix","#print axioms Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_source_nine_prefix","#check Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_growth_small_prefix","#print axioms Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_growth_small_prefix","#check Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_guarded_small_prefix","#print axioms Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_guarded_small_prefix","#check Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_nine_eleven_low_next","#print axioms Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_nine_eleven_low_next","#check Direct196Nongrowth.ThreeEntryElevenReturnInterior.return_rows_interior","#print axioms Direct196Nongrowth.ThreeEntryElevenReturnInterior.return_rows_interior","#check Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_temporal_admissible","#print axioms Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_temporal_admissible","#check Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_same_selected_count_one_interior","#print axioms Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_same_selected_count_one_interior","#check Direct196Nongrowth.ThreeEntryElevenReturnInterior.CountOneTerminalData","#print axioms Direct196Nongrowth.ThreeEntryElevenReturnInterior.CountOneTerminalData","#check Direct196Nongrowth.ThreeEntryElevenReturnInterior.SelectedInteriorData","#print axioms Direct196Nongrowth.ThreeEntryElevenReturnInterior.SelectedInteriorData","#check Direct196Nongrowth.ThreeEntryElevenReturnInterior.same_selected_eleven_return_interior","#print axioms Direct196Nongrowth.ThreeEntryElevenReturnInterior.same_selected_eleven_return_interior","#check Direct196Nongrowth.ThreeEntryElevenReturnInterior.first_hit_eleven_return_interior","#print axioms Direct196Nongrowth.ThreeEntryElevenReturnInterior.first_hit_eleven_return_interior","#check Lychrel196.orbit","#print axioms Lychrel196.orbit","#check Lychrel196.Palindrome","#print axioms Lychrel196.Palindrome","#check DecimalDigits.Canonical","#print axioms DecimalDigits.Canonical","#check DecimalDigits.value","#print axioms DecimalDigits.value","#check DecimalDigits.reflected","#print axioms DecimalDigits.reflected","#check DecimalDigits.columnSum","#print axioms DecimalDigits.columnSum","#check DecimalDigits.carry","#print axioms DecimalDigits.carry","#check DecimalDigits.output","#print axioms DecimalDigits.output","#check DecimalDigits.extended","#print axioms DecimalDigits.extended","#check FoldedDecimal.Admissible","#print axioms FoldedDecimal.Admissible","#check FoldedDecimal.nextColumns","#print axioms FoldedDecimal.nextColumns","#check FoldedDecimal.nextWidth","#print axioms FoldedDecimal.nextWidth","#check OverflowCarryNormalization.iterPairs","#print axioms OverflowCarryNormalization.iterPairs","#check DecimalDigits.column_equation","#print axioms DecimalDigits.column_equation","#check DecimalDigits.carry_bounded","#print axioms DecimalDigits.carry_bounded","#check FoldedDecimal.folded_carry_transition","#print axioms FoldedDecimal.folded_carry_transition","#check FoldedDecimal.next_column_overflow_outer","#print axioms FoldedDecimal.next_column_overflow_outer","#check FoldedDecimal.next_column_overflow_interior","#print axioms FoldedDecimal.next_column_overflow_interior","#check NormalizationBridge.canonical_admissible","#print axioms NormalizationBridge.canonical_admissible","#check Direct196Nongrowth.GlobalFrontier.NongrowthRun","#print axioms Direct196Nongrowth.GlobalFrontier.NongrowthRun","#check Direct196Nongrowth.ProfiledFrontier.ThreeProfile","#print axioms Direct196Nongrowth.ProfiledFrontier.ThreeProfile","#check Direct196Nongrowth.ProfiledFrontier.ProfiledRun","#print axioms Direct196Nongrowth.ProfiledFrontier.ProfiledRun","#check Direct196Nongrowth.FullProfiledFrontier.TerminalGuard","#print axioms Direct196Nongrowth.FullProfiledFrontier.TerminalGuard","#check Direct196Nongrowth.FullProfiledFrontier.FullProfiledRun","#print axioms Direct196Nongrowth.FullProfiledFrontier.FullProfiledRun","#check Direct196Nongrowth.EntryFrontier.EntryProfiledRun","#print axioms Direct196Nongrowth.EntryFrontier.EntryProfiledRun","#check Direct196Nongrowth.StrongEntryFrontier.StrongEntryProfiledRun","#print axioms Direct196Nongrowth.StrongEntryFrontier.StrongEntryProfiledRun","#check Direct196Nongrowth.IncomingEntryFrontier.IncomingEntryProfiledRun","#print axioms Direct196Nongrowth.IncomingEntryFrontier.IncomingEntryProfiledRun","#check Direct196Nongrowth.IncomingEntryFrontier.IncomingEntryNongrowthBranch","#print axioms Direct196Nongrowth.IncomingEntryFrontier.IncomingEntryNongrowthBranch","#check Direct196Nongrowth.IncomingEntryFrontier.IncomingEntryCases","#print axioms Direct196Nongrowth.IncomingEntryFrontier.IncomingEntryCases","#check Direct196Nongrowth.IncomingEntryFrontier.first_hit_incoming_entry_cases","#print axioms Direct196Nongrowth.IncomingEntryFrontier.first_hit_incoming_entry_cases","#check Direct196Nongrowth.DoubleLowGuard","#print axioms Direct196Nongrowth.DoubleLowGuard","#check Direct196Nongrowth.double_guard_excludes_three","#print axioms Direct196Nongrowth.double_guard_excludes_three","#check FoldedDecimal.folded_emission_no_overflow","#print axioms FoldedDecimal.folded_emission_no_overflow","#check FoldedDecimal.folded_emission_overflow","#print axioms FoldedDecimal.folded_emission_overflow","#check FoldedDecimal.folded_delay_update","#print axioms FoldedDecimal.folded_delay_update","#check FoldedDecimal.next_column_no_overflow","#print axioms FoldedDecimal.next_column_no_overflow","#check NormalizationBridge.admissible_congr","#print axioms NormalizationBridge.admissible_congr","#check P196.Research.Actual196OuterTenTemporalEntry.SeedDigits","#print axioms P196.Research.Actual196OuterTenTemporalEntry.SeedDigits","#check P196.Research.Actual196OuterTenTemporalEntry.ActualWidth","#print axioms P196.Research.Actual196OuterTenTemporalEntry.ActualWidth","#check P196.Research.Actual196OuterTenTemporalEntry.ActualColumns","#print axioms P196.Research.Actual196OuterTenTemporalEntry.ActualColumns","#check P196.Research.Actual196OuterTenTemporalEntry.ActualHead","#print axioms P196.Research.Actual196OuterTenTemporalEntry.ActualHead","#check P196.Research.Actual196OuterTenTemporalEntry.ActualGrowth","#print axioms P196.Research.Actual196OuterTenTemporalEntry.ActualGrowth","#check Direct196Nongrowth.FirstHitIncomingElevenTemporal.ActualHigh","#print axioms Direct196Nongrowth.FirstHitIncomingElevenTemporal.ActualHigh","#check Direct196Nongrowth.FirstHitIncomingElevenTemporal.OuterElevenEntry","#print axioms Direct196Nongrowth.FirstHitIncomingElevenTemporal.OuterElevenEntry","#check Direct196Nongrowth.FirstHitIncomingElevenTemporal.ThreeStepElevenReturn","#print axioms Direct196Nongrowth.FirstHitIncomingElevenTemporal.ThreeStepElevenReturn","#check Direct196Nongrowth.FirstHitIncomingElevenTemporal.ElevenTemporalData","#print axioms Direct196Nongrowth.FirstHitIncomingElevenTemporal.ElevenTemporalData","#check Direct196Nongrowth.FirstHitIncomingElevenTemporal.same_actual196_outer_eleven_temporal_descent","#print axioms Direct196Nongrowth.FirstHitIncomingElevenTemporal.same_actual196_outer_eleven_temporal_descent","#check Direct196Nongrowth.FirstHitElevenReturnSourceSeven.SevenReturnTerminalData","#print axioms Direct196Nongrowth.FirstHitElevenReturnSourceSeven.SevenReturnTerminalData","#check Direct196Nongrowth.FirstHitElevenReturnSourceSeven.same_actual_eleven_return_source_seven","#print axioms Direct196Nongrowth.FirstHitElevenReturnSourceSeven.same_actual_eleven_return_source_seven","#check Direct196Nongrowth.FirstHitElevenReturnSourceSeven.same_selected_eleven_return_terminal_eight","#print axioms Direct196Nongrowth.FirstHitElevenReturnSourceSeven.same_selected_eleven_return_terminal_eight","#check Direct196Nongrowth.FirstHitIncomingHeadDispatch.IncomingHeadData","#print axioms Direct196Nongrowth.FirstHitIncomingHeadDispatch.IncomingHeadData","#check Direct196Nongrowth.ThreeEntryIncomingAdjacent.IncomingPhysicalCell","#print axioms Direct196Nongrowth.ThreeEntryIncomingAdjacent.IncomingPhysicalCell","#check Direct196Nongrowth.ThreeEntryIncomingAdjacent.IncomingPairRestrictions","#print axioms Direct196Nongrowth.ThreeEntryIncomingAdjacent.IncomingPairRestrictions","#check Direct196Nongrowth.ThreeEntryIncomingAdjacent.IncomingAdjacentData","#print axioms Direct196Nongrowth.ThreeEntryIncomingAdjacent.IncomingAdjacentData","#check Direct196Nongrowth.ThreeEntryIncomingAdjacent.IncomingAdjacentProfiledRun","#print axioms Direct196Nongrowth.ThreeEntryIncomingAdjacent.IncomingAdjacentProfiledRun","#check Direct196Nongrowth.ThreeEntryIncomingAdjacent.IncomingAdjacentCases","#print axioms Direct196Nongrowth.ThreeEntryIncomingAdjacent.IncomingAdjacentCases","#check Direct196Nongrowth.ThreeEntryIncomingAdjacent.same_selected_three_incoming_adjacent","#print axioms Direct196Nongrowth.ThreeEntryIncomingAdjacent.same_selected_three_incoming_adjacent","#check Direct196Nongrowth.ThreeEntryIncomingAdjacent.first_hit_incoming_adjacent_cases","#print axioms Direct196Nongrowth.ThreeEntryIncomingAdjacent.first_hit_incoming_adjacent_cases"],"audit_queries":[["check","Direct196Nongrowth.ThreeEntryElevenReturnInterior.ReturnRows"],["axioms","Direct196Nongrowth.ThreeEntryElevenReturnInterior.ReturnRows"],["check","Direct196Nongrowth.ThreeEntryElevenReturnInterior.ReturnInteriorAt"],["axioms","Direct196Nongrowth.ThreeEntryElevenReturnInterior.ReturnInteriorAt"],["check","Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_least_failure"],["axioms","Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_least_failure"],["check","Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_first_nine_exit"],["axioms","Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_first_nine_exit"],["check","Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_nine_prefix_ports"],["axioms","Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_nine_prefix_ports"],["check","Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_low_prefix_carry"],["axioms","Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_low_prefix_carry"],["check","Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_growing_row"],["axioms","Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_growing_row"],["check","Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_source_toggle"],["axioms","Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_source_toggle"],["check","Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_source_nine_prefix"],["axioms","Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_source_nine_prefix"],["check","Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_growth_small_prefix"],["axioms","Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_growth_small_prefix"],["check","Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_guarded_small_prefix"],["axioms","Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_guarded_small_prefix"],["check","Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_nine_eleven_low_next"],["axioms","Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_nine_eleven_low_next"],["check","Direct196Nongrowth.ThreeEntryElevenReturnInterior.return_rows_interior"],["axioms","Direct196Nongrowth.ThreeEntryElevenReturnInterior.return_rows_interior"],["check","Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_temporal_admissible"],["axioms","Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_temporal_admissible"],["check","Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_same_selected_count_one_interior"],["axioms","Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_same_selected_count_one_interior"],["check","Direct196Nongrowth.ThreeEntryElevenReturnInterior.CountOneTerminalData"],["axioms","Direct196Nongrowth.ThreeEntryElevenReturnInterior.CountOneTerminalData"],["check","Direct196Nongrowth.ThreeEntryElevenReturnInterior.SelectedInteriorData"],["axioms","Direct196Nongrowth.ThreeEntryElevenReturnInterior.SelectedInteriorData"],["check","Direct196Nongrowth.ThreeEntryElevenReturnInterior.same_selected_eleven_return_interior"],["axioms","Direct196Nongrowth.ThreeEntryElevenReturnInterior.same_selected_eleven_return_interior"],["check","Direct196Nongrowth.ThreeEntryElevenReturnInterior.first_hit_eleven_return_interior"],["axioms","Direct196Nongrowth.ThreeEntryElevenReturnInterior.first_hit_eleven_return_interior"],["check","Lychrel196.orbit"],["axioms","Lychrel196.orbit"],["check","Lychrel196.Palindrome"],["axioms","Lychrel196.Palindrome"],["check","DecimalDigits.Canonical"],["axioms","DecimalDigits.Canonical"],["check","DecimalDigits.value"],["axioms","DecimalDigits.value"],["check","DecimalDigits.reflected"],["axioms","DecimalDigits.reflected"],["check","DecimalDigits.columnSum"],["axioms","DecimalDigits.columnSum"],["check","DecimalDigits.carry"],["axioms","DecimalDigits.carry"],["check","DecimalDigits.output"],["axioms","DecimalDigits.output"],["check","DecimalDigits.extended"],["axioms","DecimalDigits.extended"],["check","FoldedDecimal.Admissible"],["axioms","FoldedDecimal.Admissible"],["check","FoldedDecimal.nextColumns"],["axioms","FoldedDecimal.nextColumns"],["check","FoldedDecimal.nextWidth"],["axioms","FoldedDecimal.nextWidth"],["check","OverflowCarryNormalization.iterPairs"],["axioms","OverflowCarryNormalization.iterPairs"],["check","DecimalDigits.column_equation"],["axioms","DecimalDigits.column_equation"],["check","DecimalDigits.carry_bounded"],["axioms","DecimalDigits.carry_bounded"],["check","FoldedDecimal.folded_carry_transition"],["axioms","FoldedDecimal.folded_carry_transition"],["check","FoldedDecimal.next_column_overflow_outer"],["axioms","FoldedDecimal.next_column_overflow_outer"],["check","FoldedDecimal.next_column_overflow_interior"],["axioms","FoldedDecimal.next_column_overflow_interior"],["check","NormalizationBridge.canonical_admissible"],["axioms","NormalizationBridge.canonical_admissible"],["check","Direct196Nongrowth.GlobalFrontier.NongrowthRun"],["axioms","Direct196Nongrowth.GlobalFrontier.NongrowthRun"],["check","Direct196Nongrowth.ProfiledFrontier.ThreeProfile"],["axioms","Direct196Nongrowth.ProfiledFrontier.ThreeProfile"],["check","Direct196Nongrowth.ProfiledFrontier.ProfiledRun"],["axioms","Direct196Nongrowth.ProfiledFrontier.ProfiledRun"],["check","Direct196Nongrowth.FullProfiledFrontier.TerminalGuard"],["axioms","Direct196Nongrowth.FullProfiledFrontier.TerminalGuard"],["check","Direct196Nongrowth.FullProfiledFrontier.FullProfiledRun"],["axioms","Direct196Nongrowth.FullProfiledFrontier.FullProfiledRun"],["check","Direct196Nongrowth.EntryFrontier.EntryProfiledRun"],["axioms","Direct196Nongrowth.EntryFrontier.EntryProfiledRun"],["check","Direct196Nongrowth.StrongEntryFrontier.StrongEntryProfiledRun"],["axioms","Direct196Nongrowth.StrongEntryFrontier.StrongEntryProfiledRun"],["check","Direct196Nongrowth.IncomingEntryFrontier.IncomingEntryProfiledRun"],["axioms","Direct196Nongrowth.IncomingEntryFrontier.IncomingEntryProfiledRun"],["check","Direct196Nongrowth.IncomingEntryFrontier.IncomingEntryNongrowthBranch"],["axioms","Direct196Nongrowth.IncomingEntryFrontier.IncomingEntryNongrowthBranch"],["check","Direct196Nongrowth.IncomingEntryFrontier.IncomingEntryCases"],["axioms","Direct196Nongrowth.IncomingEntryFrontier.IncomingEntryCases"],["check","Direct196Nongrowth.IncomingEntryFrontier.first_hit_incoming_entry_cases"],["axioms","Direct196Nongrowth.IncomingEntryFrontier.first_hit_incoming_entry_cases"],["check","Direct196Nongrowth.DoubleLowGuard"],["axioms","Direct196Nongrowth.DoubleLowGuard"],["check","Direct196Nongrowth.double_guard_excludes_three"],["axioms","Direct196Nongrowth.double_guard_excludes_three"],["check","FoldedDecimal.folded_emission_no_overflow"],["axioms","FoldedDecimal.folded_emission_no_overflow"],["check","FoldedDecimal.folded_emission_overflow"],["axioms","FoldedDecimal.folded_emission_overflow"],["check","FoldedDecimal.folded_delay_update"],["axioms","FoldedDecimal.folded_delay_update"],["check","FoldedDecimal.next_column_no_overflow"],["axioms","FoldedDecimal.next_column_no_overflow"],["check","NormalizationBridge.admissible_congr"],["axioms","NormalizationBridge.admissible_congr"],["check","P196.Research.Actual196OuterTenTemporalEntry.SeedDigits"],["axioms","P196.Research.Actual196OuterTenTemporalEntry.SeedDigits"],["check","P196.Research.Actual196OuterTenTemporalEntry.ActualWidth"],["axioms","P196.Research.Actual196OuterTenTemporalEntry.ActualWidth"],["check","P196.Research.Actual196OuterTenTemporalEntry.ActualColumns"],["axioms","P196.Research.Actual196OuterTenTemporalEntry.ActualColumns"],["check","P196.Research.Actual196OuterTenTemporalEntry.ActualHead"],["axioms","P196.Research.Actual196OuterTenTemporalEntry.ActualHead"],["check","P196.Research.Actual196OuterTenTemporalEntry.ActualGrowth"],["axioms","P196.Research.Actual196OuterTenTemporalEntry.ActualGrowth"],["check","Direct196Nongrowth.FirstHitIncomingElevenTemporal.ActualHigh"],["axioms","Direct196Nongrowth.FirstHitIncomingElevenTemporal.ActualHigh"],["check","Direct196Nongrowth.FirstHitIncomingElevenTemporal.OuterElevenEntry"],["axioms","Direct196Nongrowth.FirstHitIncomingElevenTemporal.OuterElevenEntry"],["check","Direct196Nongrowth.FirstHitIncomingElevenTemporal.ThreeStepElevenReturn"],["axioms","Direct196Nongrowth.FirstHitIncomingElevenTemporal.ThreeStepElevenReturn"],["check","Direct196Nongrowth.FirstHitIncomingElevenTemporal.ElevenTemporalData"],["axioms","Direct196Nongrowth.FirstHitIncomingElevenTemporal.ElevenTemporalData"],["check","Direct196Nongrowth.FirstHitIncomingElevenTemporal.same_actual196_outer_eleven_temporal_descent"],["axioms","Direct196Nongrowth.FirstHitIncomingElevenTemporal.same_actual196_outer_eleven_temporal_descent"],["check","Direct196Nongrowth.FirstHitElevenReturnSourceSeven.SevenReturnTerminalData"],["axioms","Direct196Nongrowth.FirstHitElevenReturnSourceSeven.SevenReturnTerminalData"],["check","Direct196Nongrowth.FirstHitElevenReturnSourceSeven.same_actual_eleven_return_source_seven"],["axioms","Direct196Nongrowth.FirstHitElevenReturnSourceSeven.same_actual_eleven_return_source_seven"],["check","Direct196Nongrowth.FirstHitElevenReturnSourceSeven.same_selected_eleven_return_terminal_eight"],["axioms","Direct196Nongrowth.FirstHitElevenReturnSourceSeven.same_selected_eleven_return_terminal_eight"],["check","Direct196Nongrowth.FirstHitIncomingHeadDispatch.IncomingHeadData"],["axioms","Direct196Nongrowth.FirstHitIncomingHeadDispatch.IncomingHeadData"],["check","Direct196Nongrowth.ThreeEntryIncomingAdjacent.IncomingPhysicalCell"],["axioms","Direct196Nongrowth.ThreeEntryIncomingAdjacent.IncomingPhysicalCell"],["check","Direct196Nongrowth.ThreeEntryIncomingAdjacent.IncomingPairRestrictions"],["axioms","Direct196Nongrowth.ThreeEntryIncomingAdjacent.IncomingPairRestrictions"],["check","Direct196Nongrowth.ThreeEntryIncomingAdjacent.IncomingAdjacentData"],["axioms","Direct196Nongrowth.ThreeEntryIncomingAdjacent.IncomingAdjacentData"],["check","Direct196Nongrowth.ThreeEntryIncomingAdjacent.IncomingAdjacentProfiledRun"],["axioms","Direct196Nongrowth.ThreeEntryIncomingAdjacent.IncomingAdjacentProfiledRun"],["check","Direct196Nongrowth.ThreeEntryIncomingAdjacent.IncomingAdjacentCases"],["axioms","Direct196Nongrowth.ThreeEntryIncomingAdjacent.IncomingAdjacentCases"],["check","Direct196Nongrowth.ThreeEntryIncomingAdjacent.same_selected_three_incoming_adjacent"],["axioms","Direct196Nongrowth.ThreeEntryIncomingAdjacent.same_selected_three_incoming_adjacent"],["check","Direct196Nongrowth.ThreeEntryIncomingAdjacent.first_hit_incoming_adjacent_cases"],["axioms","Direct196Nongrowth.ThreeEntryIncomingAdjacent.first_hit_incoming_adjacent_cases"]],"audit_relative_path":"P196/Direct196Nongrowth/ThreeEntryElevenReturnInteriorAudit.lean","audit_archive_path":"source/P196.Direct196Nongrowth.ThreeEntryElevenReturnInteriorAudit.lean.txt","literal_declarations":115,"object_relative_path":"P196/Direct196Nongrowth/ThreeEntryElevenReturnInterior.olean","required_leaf_stage_order":["compile","default_replay","full_literal_audit"],"required_leaf_stage_count":3,"source_review_blob":"ffef0659ab667dc51e294ca4e4a2c13fbbd48f7d","source_review_scope":"FOCUSED_TWO_EXPLICIT_NAT_LE_TRANS_AMENDMENT_REUSING_163_336_337_429_708","source_review_passed":184,"source_status":"EXACT_TWO_TERM_REPAIR_SOURCE_ONLY_UNCOMPILED","imported_audit_authority":{"source_authority":"4f10f72ff0f0ebd7c0857479c5d3f1342580e96e","audit":{"bytes":75722,"sha256":"ab516287c872d8a8965646f84c138eaa6cc037224e8ac150234d85e563850aed","git_blob":"3bf7cd56062ee39756fc6a3224881656347e0ae6"},"independent_review":{"commit":"38ae059df5eee0f008f3049d73a404f75002cee1","pin":{"bytes":9111,"sha256":"1ffa796137eeb7b2fa9c70358b6b4adfad01abf7d2c6b8b40e70a9c8b3fb82ce","git_blob":"ffef0659ab667dc51e294ca4e4a2c13fbbd48f7d"},"passed":184,"failed":0,"returned":{"bytes":10932,"sha256":"c7caa1d9e412f03594a44bbcfe4681997565b6119ae1387cba0e37d17559ccab","git_blob":"b8255498786ecff05b2886147b487e37439466f4"}},"historical_whole_scope":"337/429/708/336 and163 remain separately qualified;184 covers only exact two-term Nat.le_trans amendment.","canonical_layout":"Original d32 canonical-directory source/audit staging preserved."},"activation_authority":"NONE_INACTIVE_PREPARATION","provider_execution_permitted":false},{"module":"P196.Actual196NongrowthAdjacency.SourceNineFourthGap","source_pin":[4489,"38c0d67d65a3d537bb38bf454f1844796390d28ad1ada32d50d46af4a679b85c"],"source_git_sha1":"60c8d5a376f0d72824e22ddd1c492de51e4371a8","source_imports":["P196.Direct196Nongrowth.ThreeEntryElevenReturnInterior","Lean.PrivateName"],"source_commands":["#print axioms supplied_return_source_nine_fourth_gap"],"source_queries":[["axioms","P196.Actual196NongrowthAdjacency.SourceNineFourthGap.supplied_return_source_nine_fourth_gap"]],"source_relative_path":"P196/Actual196NongrowthAdjacency/SourceNineFourthGap.lean","source_archive_path":"source/P196.Actual196NongrowthAdjacency.SourceNineFourthGap.lean.txt","audit_pin":[76403,"1f6e6a2ba92e5d363aa4054d273f12a32ada72bb66d3d1d3cad463dd9fc90b97"],"audit_git_sha1":"dd5718172bf37d31b58d9f2b54159addbcd3a0db","audit_imports":["P196.Actual196NongrowthAdjacency.SourceNineFourthGap","P196.Direct196Nongrowth.ThreeEntryElevenReturnInterior","Lean.PrivateName"],"audit_commands":["#check Direct196Nongrowth.ThreeEntryElevenReturnInterior.ReturnRows","#print axioms Direct196Nongrowth.ThreeEntryElevenReturnInterior.ReturnRows","#check Direct196Nongrowth.ThreeEntryElevenReturnInterior.ReturnInteriorAt","#print axioms Direct196Nongrowth.ThreeEntryElevenReturnInterior.ReturnInteriorAt","#check Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_least_failure","#print axioms Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_least_failure","#check Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_first_nine_exit","#print axioms Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_first_nine_exit","#check Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_nine_prefix_ports","#print axioms Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_nine_prefix_ports","#check Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_low_prefix_carry","#print axioms Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_low_prefix_carry","#check Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_growing_row","#print axioms Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_growing_row","#check Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_source_toggle","#print axioms Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_source_toggle","#check Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_source_nine_prefix","#print axioms Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_source_nine_prefix","#check Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_growth_small_prefix","#print axioms Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_growth_small_prefix","#check Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_guarded_small_prefix","#print axioms Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_guarded_small_prefix","#check Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_nine_eleven_low_next","#print axioms Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_nine_eleven_low_next","#check Direct196Nongrowth.ThreeEntryElevenReturnInterior.return_rows_interior","#print axioms Direct196Nongrowth.ThreeEntryElevenReturnInterior.return_rows_interior","#check Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_temporal_admissible","#print axioms Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_temporal_admissible","#check Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_same_selected_count_one_interior","#print axioms Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_same_selected_count_one_interior","#check Direct196Nongrowth.ThreeEntryElevenReturnInterior.CountOneTerminalData","#print axioms Direct196Nongrowth.ThreeEntryElevenReturnInterior.CountOneTerminalData","#check Direct196Nongrowth.ThreeEntryElevenReturnInterior.SelectedInteriorData","#print axioms Direct196Nongrowth.ThreeEntryElevenReturnInterior.SelectedInteriorData","#check Direct196Nongrowth.ThreeEntryElevenReturnInterior.same_selected_eleven_return_interior","#print axioms Direct196Nongrowth.ThreeEntryElevenReturnInterior.same_selected_eleven_return_interior","#check Direct196Nongrowth.ThreeEntryElevenReturnInterior.first_hit_eleven_return_interior","#print axioms Direct196Nongrowth.ThreeEntryElevenReturnInterior.first_hit_eleven_return_interior","#check Lychrel196.orbit","#print axioms Lychrel196.orbit","#check Lychrel196.Palindrome","#print axioms Lychrel196.Palindrome","#check DecimalDigits.Canonical","#print axioms DecimalDigits.Canonical","#check DecimalDigits.value","#print axioms DecimalDigits.value","#check DecimalDigits.reflected","#print axioms DecimalDigits.reflected","#check DecimalDigits.columnSum","#print axioms DecimalDigits.columnSum","#check DecimalDigits.carry","#print axioms DecimalDigits.carry","#check DecimalDigits.output","#print axioms DecimalDigits.output","#check DecimalDigits.extended","#print axioms DecimalDigits.extended","#check FoldedDecimal.Admissible","#print axioms FoldedDecimal.Admissible","#check FoldedDecimal.nextColumns","#print axioms FoldedDecimal.nextColumns","#check FoldedDecimal.nextWidth","#print axioms FoldedDecimal.nextWidth","#check OverflowCarryNormalization.iterPairs","#print axioms OverflowCarryNormalization.iterPairs","#check DecimalDigits.column_equation","#print axioms DecimalDigits.column_equation","#check DecimalDigits.carry_bounded","#print axioms DecimalDigits.carry_bounded","#check FoldedDecimal.folded_carry_transition","#print axioms FoldedDecimal.folded_carry_transition","#check FoldedDecimal.next_column_overflow_outer","#print axioms FoldedDecimal.next_column_overflow_outer","#check FoldedDecimal.next_column_overflow_interior","#print axioms FoldedDecimal.next_column_overflow_interior","#check NormalizationBridge.canonical_admissible","#print axioms NormalizationBridge.canonical_admissible","#check Direct196Nongrowth.GlobalFrontier.NongrowthRun","#print axioms Direct196Nongrowth.GlobalFrontier.NongrowthRun","#check Direct196Nongrowth.ProfiledFrontier.ThreeProfile","#print axioms Direct196Nongrowth.ProfiledFrontier.ThreeProfile","#check Direct196Nongrowth.ProfiledFrontier.ProfiledRun","#print axioms Direct196Nongrowth.ProfiledFrontier.ProfiledRun","#check Direct196Nongrowth.FullProfiledFrontier.TerminalGuard","#print axioms Direct196Nongrowth.FullProfiledFrontier.TerminalGuard","#check Direct196Nongrowth.FullProfiledFrontier.FullProfiledRun","#print axioms Direct196Nongrowth.FullProfiledFrontier.FullProfiledRun","#check Direct196Nongrowth.EntryFrontier.EntryProfiledRun","#print axioms Direct196Nongrowth.EntryFrontier.EntryProfiledRun","#check Direct196Nongrowth.StrongEntryFrontier.StrongEntryProfiledRun","#print axioms Direct196Nongrowth.StrongEntryFrontier.StrongEntryProfiledRun","#check Direct196Nongrowth.IncomingEntryFrontier.IncomingEntryProfiledRun","#print axioms Direct196Nongrowth.IncomingEntryFrontier.IncomingEntryProfiledRun","#check Direct196Nongrowth.IncomingEntryFrontier.IncomingEntryNongrowthBranch","#print axioms Direct196Nongrowth.IncomingEntryFrontier.IncomingEntryNongrowthBranch","#check Direct196Nongrowth.IncomingEntryFrontier.IncomingEntryCases","#print axioms Direct196Nongrowth.IncomingEntryFrontier.IncomingEntryCases","#check Direct196Nongrowth.IncomingEntryFrontier.first_hit_incoming_entry_cases","#print axioms Direct196Nongrowth.IncomingEntryFrontier.first_hit_incoming_entry_cases","#check Direct196Nongrowth.DoubleLowGuard","#print axioms Direct196Nongrowth.DoubleLowGuard","#check Direct196Nongrowth.double_guard_excludes_three","#print axioms Direct196Nongrowth.double_guard_excludes_three","#check FoldedDecimal.folded_emission_no_overflow","#print axioms FoldedDecimal.folded_emission_no_overflow","#check FoldedDecimal.folded_emission_overflow","#print axioms FoldedDecimal.folded_emission_overflow","#check FoldedDecimal.folded_delay_update","#print axioms FoldedDecimal.folded_delay_update","#check FoldedDecimal.next_column_no_overflow","#print axioms FoldedDecimal.next_column_no_overflow","#check NormalizationBridge.admissible_congr","#print axioms NormalizationBridge.admissible_congr","#check P196.Research.Actual196OuterTenTemporalEntry.SeedDigits","#print axioms P196.Research.Actual196OuterTenTemporalEntry.SeedDigits","#check P196.Research.Actual196OuterTenTemporalEntry.ActualWidth","#print axioms P196.Research.Actual196OuterTenTemporalEntry.ActualWidth","#check P196.Research.Actual196OuterTenTemporalEntry.ActualColumns","#print axioms P196.Research.Actual196OuterTenTemporalEntry.ActualColumns","#check P196.Research.Actual196OuterTenTemporalEntry.ActualHead","#print axioms P196.Research.Actual196OuterTenTemporalEntry.ActualHead","#check P196.Research.Actual196OuterTenTemporalEntry.ActualGrowth","#print axioms P196.Research.Actual196OuterTenTemporalEntry.ActualGrowth","#check Direct196Nongrowth.FirstHitIncomingElevenTemporal.ActualHigh","#print axioms Direct196Nongrowth.FirstHitIncomingElevenTemporal.ActualHigh","#check Direct196Nongrowth.FirstHitIncomingElevenTemporal.OuterElevenEntry","#print axioms Direct196Nongrowth.FirstHitIncomingElevenTemporal.OuterElevenEntry","#check Direct196Nongrowth.FirstHitIncomingElevenTemporal.ThreeStepElevenReturn","#print axioms Direct196Nongrowth.FirstHitIncomingElevenTemporal.ThreeStepElevenReturn","#check Direct196Nongrowth.FirstHitIncomingElevenTemporal.ElevenTemporalData","#print axioms Direct196Nongrowth.FirstHitIncomingElevenTemporal.ElevenTemporalData","#check Direct196Nongrowth.FirstHitIncomingElevenTemporal.same_actual196_outer_eleven_temporal_descent","#print axioms Direct196Nongrowth.FirstHitIncomingElevenTemporal.same_actual196_outer_eleven_temporal_descent","#check Direct196Nongrowth.FirstHitElevenReturnSourceSeven.SevenReturnTerminalData","#print axioms Direct196Nongrowth.FirstHitElevenReturnSourceSeven.SevenReturnTerminalData","#check Direct196Nongrowth.FirstHitElevenReturnSourceSeven.same_actual_eleven_return_source_seven","#print axioms Direct196Nongrowth.FirstHitElevenReturnSourceSeven.same_actual_eleven_return_source_seven","#check Direct196Nongrowth.FirstHitElevenReturnSourceSeven.same_selected_eleven_return_terminal_eight","#print axioms Direct196Nongrowth.FirstHitElevenReturnSourceSeven.same_selected_eleven_return_terminal_eight","#check Direct196Nongrowth.FirstHitIncomingHeadDispatch.IncomingHeadData","#print axioms Direct196Nongrowth.FirstHitIncomingHeadDispatch.IncomingHeadData","#check Direct196Nongrowth.ThreeEntryIncomingAdjacent.IncomingPhysicalCell","#print axioms Direct196Nongrowth.ThreeEntryIncomingAdjacent.IncomingPhysicalCell","#check Direct196Nongrowth.ThreeEntryIncomingAdjacent.IncomingPairRestrictions","#print axioms Direct196Nongrowth.ThreeEntryIncomingAdjacent.IncomingPairRestrictions","#check Direct196Nongrowth.ThreeEntryIncomingAdjacent.IncomingAdjacentData","#print axioms Direct196Nongrowth.ThreeEntryIncomingAdjacent.IncomingAdjacentData","#check Direct196Nongrowth.ThreeEntryIncomingAdjacent.IncomingAdjacentProfiledRun","#print axioms Direct196Nongrowth.ThreeEntryIncomingAdjacent.IncomingAdjacentProfiledRun","#check Direct196Nongrowth.ThreeEntryIncomingAdjacent.IncomingAdjacentCases","#print axioms Direct196Nongrowth.ThreeEntryIncomingAdjacent.IncomingAdjacentCases","#check Direct196Nongrowth.ThreeEntryIncomingAdjacent.same_selected_three_incoming_adjacent","#print axioms Direct196Nongrowth.ThreeEntryIncomingAdjacent.same_selected_three_incoming_adjacent","#check Direct196Nongrowth.ThreeEntryIncomingAdjacent.first_hit_incoming_adjacent_cases","#print axioms Direct196Nongrowth.ThreeEntryIncomingAdjacent.first_hit_incoming_adjacent_cases","#check supplied_return_source_nine_fourth_gap","#print axioms supplied_return_source_nine_fourth_gap"],"audit_queries":[["check","Direct196Nongrowth.ThreeEntryElevenReturnInterior.ReturnRows"],["axioms","Direct196Nongrowth.ThreeEntryElevenReturnInterior.ReturnRows"],["check","Direct196Nongrowth.ThreeEntryElevenReturnInterior.ReturnInteriorAt"],["axioms","Direct196Nongrowth.ThreeEntryElevenReturnInterior.ReturnInteriorAt"],["check","Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_least_failure"],["axioms","Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_least_failure"],["check","Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_first_nine_exit"],["axioms","Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_first_nine_exit"],["check","Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_nine_prefix_ports"],["axioms","Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_nine_prefix_ports"],["check","Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_low_prefix_carry"],["axioms","Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_low_prefix_carry"],["check","Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_growing_row"],["axioms","Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_growing_row"],["check","Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_source_toggle"],["axioms","Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_source_toggle"],["check","Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_source_nine_prefix"],["axioms","Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_source_nine_prefix"],["check","Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_growth_small_prefix"],["axioms","Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_growth_small_prefix"],["check","Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_guarded_small_prefix"],["axioms","Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_guarded_small_prefix"],["check","Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_nine_eleven_low_next"],["axioms","Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_nine_eleven_low_next"],["check","Direct196Nongrowth.ThreeEntryElevenReturnInterior.return_rows_interior"],["axioms","Direct196Nongrowth.ThreeEntryElevenReturnInterior.return_rows_interior"],["check","Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_temporal_admissible"],["axioms","Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_temporal_admissible"],["check","Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_same_selected_count_one_interior"],["axioms","Direct196Nongrowth.ThreeEntryElevenReturnInterior.ImportedNativeAudit.literal_private_same_selected_count_one_interior"],["check","Direct196Nongrowth.ThreeEntryElevenReturnInterior.CountOneTerminalData"],["axioms","Direct196Nongrowth.ThreeEntryElevenReturnInterior.CountOneTerminalData"],["check","Direct196Nongrowth.ThreeEntryElevenReturnInterior.SelectedInteriorData"],["axioms","Direct196Nongrowth.ThreeEntryElevenReturnInterior.SelectedInteriorData"],["check","Direct196Nongrowth.ThreeEntryElevenReturnInterior.same_selected_eleven_return_interior"],["axioms","Direct196Nongrowth.ThreeEntryElevenReturnInterior.same_selected_eleven_return_interior"],["check","Direct196Nongrowth.ThreeEntryElevenReturnInterior.first_hit_eleven_return_interior"],["axioms","Direct196Nongrowth.ThreeEntryElevenReturnInterior.first_hit_eleven_return_interior"],["check","Lychrel196.orbit"],["axioms","Lychrel196.orbit"],["check","Lychrel196.Palindrome"],["axioms","Lychrel196.Palindrome"],["check","DecimalDigits.Canonical"],["axioms","DecimalDigits.Canonical"],["check","DecimalDigits.value"],["axioms","DecimalDigits.value"],["check","DecimalDigits.reflected"],["axioms","DecimalDigits.reflected"],["check","DecimalDigits.columnSum"],["axioms","DecimalDigits.columnSum"],["check","DecimalDigits.carry"],["axioms","DecimalDigits.carry"],["check","DecimalDigits.output"],["axioms","DecimalDigits.output"],["check","DecimalDigits.extended"],["axioms","DecimalDigits.extended"],["check","FoldedDecimal.Admissible"],["axioms","FoldedDecimal.Admissible"],["check","FoldedDecimal.nextColumns"],["axioms","FoldedDecimal.nextColumns"],["check","FoldedDecimal.nextWidth"],["axioms","FoldedDecimal.nextWidth"],["check","OverflowCarryNormalization.iterPairs"],["axioms","OverflowCarryNormalization.iterPairs"],["check","DecimalDigits.column_equation"],["axioms","DecimalDigits.column_equation"],["check","DecimalDigits.carry_bounded"],["axioms","DecimalDigits.carry_bounded"],["check","FoldedDecimal.folded_carry_transition"],["axioms","FoldedDecimal.folded_carry_transition"],["check","FoldedDecimal.next_column_overflow_outer"],["axioms","FoldedDecimal.next_column_overflow_outer"],["check","FoldedDecimal.next_column_overflow_interior"],["axioms","FoldedDecimal.next_column_overflow_interior"],["check","NormalizationBridge.canonical_admissible"],["axioms","NormalizationBridge.canonical_admissible"],["check","Direct196Nongrowth.GlobalFrontier.NongrowthRun"],["axioms","Direct196Nongrowth.GlobalFrontier.NongrowthRun"],["check","Direct196Nongrowth.ProfiledFrontier.ThreeProfile"],["axioms","Direct196Nongrowth.ProfiledFrontier.ThreeProfile"],["check","Direct196Nongrowth.ProfiledFrontier.ProfiledRun"],["axioms","Direct196Nongrowth.ProfiledFrontier.ProfiledRun"],["check","Direct196Nongrowth.FullProfiledFrontier.TerminalGuard"],["axioms","Direct196Nongrowth.FullProfiledFrontier.TerminalGuard"],["check","Direct196Nongrowth.FullProfiledFrontier.FullProfiledRun"],["axioms","Direct196Nongrowth.FullProfiledFrontier.FullProfiledRun"],["check","Direct196Nongrowth.EntryFrontier.EntryProfiledRun"],["axioms","Direct196Nongrowth.EntryFrontier.EntryProfiledRun"],["check","Direct196Nongrowth.StrongEntryFrontier.StrongEntryProfiledRun"],["axioms","Direct196Nongrowth.StrongEntryFrontier.StrongEntryProfiledRun"],["check","Direct196Nongrowth.IncomingEntryFrontier.IncomingEntryProfiledRun"],["axioms","Direct196Nongrowth.IncomingEntryFrontier.IncomingEntryProfiledRun"],["check","Direct196Nongrowth.IncomingEntryFrontier.IncomingEntryNongrowthBranch"],["axioms","Direct196Nongrowth.IncomingEntryFrontier.IncomingEntryNongrowthBranch"],["check","Direct196Nongrowth.IncomingEntryFrontier.IncomingEntryCases"],["axioms","Direct196Nongrowth.IncomingEntryFrontier.IncomingEntryCases"],["check","Direct196Nongrowth.IncomingEntryFrontier.first_hit_incoming_entry_cases"],["axioms","Direct196Nongrowth.IncomingEntryFrontier.first_hit_incoming_entry_cases"],["check","Direct196Nongrowth.DoubleLowGuard"],["axioms","Direct196Nongrowth.DoubleLowGuard"],["check","Direct196Nongrowth.double_guard_excludes_three"],["axioms","Direct196Nongrowth.double_guard_excludes_three"],["check","FoldedDecimal.folded_emission_no_overflow"],["axioms","FoldedDecimal.folded_emission_no_overflow"],["check","FoldedDecimal.folded_emission_overflow"],["axioms","FoldedDecimal.folded_emission_overflow"],["check","FoldedDecimal.folded_delay_update"],["axioms","FoldedDecimal.folded_delay_update"],["check","FoldedDecimal.next_column_no_overflow"],["axioms","FoldedDecimal.next_column_no_overflow"],["check","NormalizationBridge.admissible_congr"],["axioms","NormalizationBridge.admissible_congr"],["check","P196.Research.Actual196OuterTenTemporalEntry.SeedDigits"],["axioms","P196.Research.Actual196OuterTenTemporalEntry.SeedDigits"],["check","P196.Research.Actual196OuterTenTemporalEntry.ActualWidth"],["axioms","P196.Research.Actual196OuterTenTemporalEntry.ActualWidth"],["check","P196.Research.Actual196OuterTenTemporalEntry.ActualColumns"],["axioms","P196.Research.Actual196OuterTenTemporalEntry.ActualColumns"],["check","P196.Research.Actual196OuterTenTemporalEntry.ActualHead"],["axioms","P196.Research.Actual196OuterTenTemporalEntry.ActualHead"],["check","P196.Research.Actual196OuterTenTemporalEntry.ActualGrowth"],["axioms","P196.Research.Actual196OuterTenTemporalEntry.ActualGrowth"],["check","Direct196Nongrowth.FirstHitIncomingElevenTemporal.ActualHigh"],["axioms","Direct196Nongrowth.FirstHitIncomingElevenTemporal.ActualHigh"],["check","Direct196Nongrowth.FirstHitIncomingElevenTemporal.OuterElevenEntry"],["axioms","Direct196Nongrowth.FirstHitIncomingElevenTemporal.OuterElevenEntry"],["check","Direct196Nongrowth.FirstHitIncomingElevenTemporal.ThreeStepElevenReturn"],["axioms","Direct196Nongrowth.FirstHitIncomingElevenTemporal.ThreeStepElevenReturn"],["check","Direct196Nongrowth.FirstHitIncomingElevenTemporal.ElevenTemporalData"],["axioms","Direct196Nongrowth.FirstHitIncomingElevenTemporal.ElevenTemporalData"],["check","Direct196Nongrowth.FirstHitIncomingElevenTemporal.same_actual196_outer_eleven_temporal_descent"],["axioms","Direct196Nongrowth.FirstHitIncomingElevenTemporal.same_actual196_outer_eleven_temporal_descent"],["check","Direct196Nongrowth.FirstHitElevenReturnSourceSeven.SevenReturnTerminalData"],["axioms","Direct196Nongrowth.FirstHitElevenReturnSourceSeven.SevenReturnTerminalData"],["check","Direct196Nongrowth.FirstHitElevenReturnSourceSeven.same_actual_eleven_return_source_seven"],["axioms","Direct196Nongrowth.FirstHitElevenReturnSourceSeven.same_actual_eleven_return_source_seven"],["check","Direct196Nongrowth.FirstHitElevenReturnSourceSeven.same_selected_eleven_return_terminal_eight"],["axioms","Direct196Nongrowth.FirstHitElevenReturnSourceSeven.same_selected_eleven_return_terminal_eight"],["check","Direct196Nongrowth.FirstHitIncomingHeadDispatch.IncomingHeadData"],["axioms","Direct196Nongrowth.FirstHitIncomingHeadDispatch.IncomingHeadData"],["check","Direct196Nongrowth.ThreeEntryIncomingAdjacent.IncomingPhysicalCell"],["axioms","Direct196Nongrowth.ThreeEntryIncomingAdjacent.IncomingPhysicalCell"],["check","Direct196Nongrowth.ThreeEntryIncomingAdjacent.IncomingPairRestrictions"],["axioms","Direct196Nongrowth.ThreeEntryIncomingAdjacent.IncomingPairRestrictions"],["check","Direct196Nongrowth.ThreeEntryIncomingAdjacent.IncomingAdjacentData"],["axioms","Direct196Nongrowth.ThreeEntryIncomingAdjacent.IncomingAdjacentData"],["check","Direct196Nongrowth.ThreeEntryIncomingAdjacent.IncomingAdjacentProfiledRun"],["axioms","Direct196Nongrowth.ThreeEntryIncomingAdjacent.IncomingAdjacentProfiledRun"],["check","Direct196Nongrowth.ThreeEntryIncomingAdjacent.IncomingAdjacentCases"],["axioms","Direct196Nongrowth.ThreeEntryIncomingAdjacent.IncomingAdjacentCases"],["check","Direct196Nongrowth.ThreeEntryIncomingAdjacent.same_selected_three_incoming_adjacent"],["axioms","Direct196Nongrowth.ThreeEntryIncomingAdjacent.same_selected_three_incoming_adjacent"],["check","Direct196Nongrowth.ThreeEntryIncomingAdjacent.first_hit_incoming_adjacent_cases"],["axioms","Direct196Nongrowth.ThreeEntryIncomingAdjacent.first_hit_incoming_adjacent_cases"],["check","P196.Actual196NongrowthAdjacency.SourceNineFourthGap.supplied_return_source_nine_fourth_gap"],["axioms","P196.Actual196NongrowthAdjacency.SourceNineFourthGap.supplied_return_source_nine_fourth_gap"]],"audit_relative_path":"P196/Actual196NongrowthAdjacency/SourceNineFourthGapAudit.lean","audit_archive_path":"source/P196.Actual196NongrowthAdjacency.SourceNineFourthGapAudit.lean.txt","literal_declarations":116,"object_relative_path":"P196/Actual196NongrowthAdjacency/SourceNineFourthGap.olean","required_leaf_stage_order":["compile","default_replay","full_literal_audit"],"required_leaf_stage_count":3,"source_review_blob":"0e3af10b5fcc7ba3f8f60151477a9b976084ef28","source_review_scope":"SOLE_COMPLETE_SOURCE_AND_FULL_IMPORTED_AUDIT_REVIEW","source_review_passed":190,"source_status":"ORIGINAL_UNRUN_GAP_SOURCE_CLAIM_CONSUMED_SEPARATE_CONTINUATION_REQUIRED","imported_audit_authority":{"commit":"34f6c9364f4c3dae0b1e2db40243ba2d83292873","whole_audit":{"bytes":76403,"sha256":"1f6e6a2ba92e5d363aa4054d273f12a32ada72bb66d3d1d3cad463dd9fc90b97","git_blob":"dd5718172bf37d31b58d9f2b54159addbcd3a0db"},"independent_review":{"pin":{"bytes":17573,"sha256":"8aa4967d8c0698a6cb63051c888913de619567ea061464d4f50d48099451c563","git_blob":"0e3af10b5fcc7ba3f8f60151477a9b976084ef28"},"returned":{"bytes":10732,"sha256":"49d329ea409102068a844434b4337b66e3ca906935f7b29bdd24e9edb17947b5","git_blob":"3ea01444351a25314fcbac7fae5fa366dfae047e"},"checks":190,"failed":0},"qualification":"Includes literal original Interior audit followed by one complete public application and exact check/axiom pair; the source is unchanged."},"activation_authority":"NONE_INACTIVE_PREPARATION","provider_execution_permitted":false}]''')
IMPORTED_AUDIT_REVIEW_PIN = (56592, "a092ac3dfec18ef244074b63ccee18e28fa53ad211ed6b8640c9491afd5d3e8a")
IMPORTED_AUDIT_REVIEW_GIT = "063200763433b4945ccf99c90ec5af952361a42c"
ACTIVATION_KEY = "16972726effb0a4f45c96fdceaa09480a1b97bd16f5a70b6ddb53acdba254804"
STANDARD_PINS = (298950, "3ed3dbdaa60c313d25c44331f1cb4bb492d0053ae7ec79406fa106b2e7bae124")
LEAN_SHA = "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
CHECKER_REF = "e11f65c651edd58d68ba260015d2bfde5102cd7f"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
LIMITS = {"memory_bytes": 8 * 1024**3, "cpu_seconds": 600,
          "wall_seconds": 600, "stack_bytes": 64 * 1024**2,
          "output_file_bytes": 64 * 1024**2,
          "tooling_file_bytes": 512 * 1024**2, "cpu_count": 1}
RUNNER_BUDGET_NS = 750 * 10**9
CARRIED_PRIOR_CHARGE_NS = 352528259581
PRIOR_ATTEMPT_ACCOUNTING = json.loads(r'''{"schema":"p196-three-closed-attempts-gap-continuation-accounting-v1","status":"EXACT_THREE_ORIGINAL_WHOLE_CHARGES_BOUND","ready":true,"cumulative_cap_ns":750000000000,"prior_total_charge_ns":352528259581,"remaining_before_new_bootstrap_ns":397471740419,"refund":false,"c2_selected":false,"unrun_continuation_reused":false,"original_attempts":[{"run":53212731435,"job":164785132053,"head":"5e757ae009f0f5c57d323a5d7763fa7848aa67c7","attempt":1,"receipt":{"commit":"6d6fa18635e545005e20e7d16aedd09d32b11368","path":"research/checkpoints/actual196-manager-interior-second-high-original-run-53212731435/public/LEAN_VERIFICATION.redacted.json","pin":{"bytes":766913,"sha256":"53a15241314af2aec0e8adcc13021734f12a04b31de8c6fd031ad7a39e85b2fe","git_blob":"adf3d154178627d9da489ad14e4737028e52bb21"}},"whole_charge_ns":113860630803,"whole_charge_seconds":"113.860630803","accepted_modules":[],"c2_status":"UNRUN","target_order":["P196.Direct196Nongrowth.ThreeEntryElevenReturnInterior","P196.Direct196Nongrowth.ThreeEntryElevenReturnSecondHighModel"]},{"run":53219270295,"job":164805788990,"head":"3e7d47acd1a300b7450d6c0be495cd3c64c7ff46","attempt":1,"receipt":{"commit":"622aa4310041ef3ca001aae4489dd462503879b3","path":"research/checkpoints/actual196-interior-c2-unrun-continuation/artifact-recovery/original-run-53219270295/public/LEAN_VERIFICATION.redacted.json","pin":{"bytes":770787,"sha256":"4bf149e5d9ff9cb3185f100e03d2ff34042b36f562ff36519784af2eea37a40b","git_blob":"a411426009a0eafee4bbf9cd7503168c137d1559"}},"whole_charge_ns":126628945516,"whole_charge_seconds":"126.628945516","accepted_modules":[],"c2_status":"UNRUN","original_artifact":{"repository":"taco-jpg/p196-algorithm","repository_id":1417407400,"run":53219270295,"job":164805788990,"head":"3e7d47acd1a300b7450d6c0be495cd3c64c7ff46","attempt":1,"artifact_id":18432598263,"artifact_name":"p196-owner-manager-first-pair-source-seven-compatible-native-53219270295-1","archive_bytes":3823085,"archive_sha256":"05ccde4134f3a00220b37d3580b5c6acf2ba2c5b0c52c8f36e070e8a3f0d72b5","original_files":31,"activation_pin":{"bytes":32669,"sha256":"97e4c7396068d6781293e69896afe222d360b551fa9ac72eb3fe7e14197b9ed7","git_blob":"6750ab7f6e83ff499271144783c7b84b57dc13e7"},"runner_pin":{"bytes":156088,"sha256":"38e19d9f9504235910c020530ab0e243ebf1b4d7ced256e193cef62d1d22fb8a","git_blob":"62adbcd65e95b8846bf70587181c1225b7cf3bf6"},"workflow_sha256":"971ee558054960e4606e0228ffd8969bc2a1f18b43d7d1464e2fa7f8e1e76a16","original_job_log":{"bytes":19643,"git_blob":"94df66afab0b5fb97982d8a0fdec408775ea4609","already_fetched_once_by_root":true,"refetch_permitted":false}},"target_order":["P196.Direct196Nongrowth.ThreeEntryElevenReturnInterior","P196.Direct196Nongrowth.ThreeEntryElevenReturnSecondHighModel"]},{"run":53224913688,"job":164824089258,"head":"6b04cab1f751f6a49e1c7436c4ceb47dd62c029d","attempt":1,"receipt":{"commit":"4f10f72ff0f0ebd7c0857479c5d3f1342580e96e","path":"research/checkpoints/actual196-interior-explicit-nat-le-trans/source-only/original-run-53224913688/LEAN_VERIFICATION.redacted.json","pin":{"bytes":775110,"sha256":"f20bc8c0d9efa9577121c39a505ffdaf55bbd894b942821de3357bf107e48d4e","git_blob":"5de5f2583e260ea8c461699f5f3a65311bae2196"}},"whole_charge_ns":112038683262,"whole_charge_seconds":"112.038683262","accepted_modules":[],"unrun_module":"P196.Actual196NongrowthAdjacency.SourceNineFourthGap","unrun_status":"UNRUN","target_order":["P196.Direct196Nongrowth.ThreeEntryElevenReturnInterior","P196.Actual196NongrowthAdjacency.SourceNineFourthGap"],"original_artifact":{"id":18434609026,"bytes":3866946,"sha256":"6aa650e3f7a208fd9519b3b3668a46a8b7ddd540e1a75c4f5903ba7f324e00de"}}],"preserved_c2_records":[{"kind":"ORIGINAL_SOURCE_CLAIM","commit":"5e757ae009f0f5c57d323a5d7763fa7848aa67c7","path":"research/checkpoints/owner-native-verification/claims/796c8cdbd62e1dbc9882beab1083cfba245f807181e89bdb67273a37cc2725b6.json","pin":{"bytes":3891,"sha256":"288dfe78d75fc36fbbc7149d9dff86e9ca5f08fbe79b689bae34b1adc4d2d7ca","git_blob":"842c840862149c1950cd998970dfd49667a2a803"},"creation_head":"5e757ae009f0f5c57d323a5d7763fa7848aa67c7"},{"kind":"CONSUMED_UNRUN_CONTINUATION","commit":"3e7d47acd1a300b7450d6c0be495cd3c64c7ff46","path":"research/checkpoints/owner-native-verification/continuations/796c8cdbd62e1dbc9882beab1083cfba245f807181e89bdb67273a37cc2725b6.json","pin":{"bytes":6507,"sha256":"db3dec9ef1172747d2f0c0de368a883a1bbde5ae24f77e2577016cefdf8de3ee","git_blob":"ec73f79a87470c105859e7284975c3c80721a878"},"creation_head":"3e7d47acd1a300b7450d6c0be495cd3c64c7ff46"}],"qualification":"One fresh repaired Interior source claim and one distinct UNRUN Gap continuation are proposed. All three original closed whole charges and all four consumed records remain immutable. No C2 target, C2 continuation reuse, original Gap claim reuse, budget reset or refund.","gap_source_claim_reused":false,"preserved_fresh_pair_records":[{"kind":"CONSUMED_FAILED_INTERIOR_SOURCE_CLAIM","commit":"6b04cab1f751f6a49e1c7436c4ceb47dd62c029d","path":"research/checkpoints/owner-native-verification/claims/75bc126df52ec85da06cb728f0b936b2cb963bc1a263492daafb64d94e7722f8.json","pin":{"bytes":8802,"sha256":"b102605de78207810c44922cf676bc722fd5a542818bf2b18d82851a7fce7551","git_blob":"a80753e7d20630eee0aa81bf7ebd504c0255f58b"},"creation_head":"6b04cab1f751f6a49e1c7436c4ceb47dd62c029d"},{"kind":"CONSUMED_UNRUN_GAP_SOURCE_CLAIM","commit":"6b04cab1f751f6a49e1c7436c4ceb47dd62c029d","path":"research/checkpoints/owner-native-verification/claims/38c0d67d65a3d537bb38bf454f1844796390d28ad1ada32d50d46af4a679b85c.json","pin":{"bytes":8799,"sha256":"7fdb921d9764da1c090a28a2c23916a5ed52c95239803bc31b6e7a4558621ff6","git_blob":"317f3e3742daf40c9f3e5f6662164fdb69c4d496"},"creation_head":"6b04cab1f751f6a49e1c7436c4ceb47dd62c029d"}]}''')
GAP_UNRUN_CONTINUATION = json.loads(r'''{"schema":"p196-exact-original-unrun-gap-continuation-v1","module":"P196.Actual196NongrowthAdjacency.SourceNineFourthGap","original_run":53224913688,"original_job":164824089258,"original_head":"6b04cab1f751f6a49e1c7436c4ceb47dd62c029d","original_activation_id":"root95-fresh-interior-gap-1798850633000-d7654078","original_activation":{"commit":"6b04cab1f751f6a49e1c7436c4ceb47dd62c029d","path":"research/checkpoints/actual196-interior-source-nine-gap-fresh-pair/bounded-profile/activations/d765407807639805dda0b0f853e0f9c5f39da5f1157a65359bdd835aa5d1ddf2.json","pin":{"bytes":35979,"sha256":"0a93c308e5da407740b12c4165adbc346f6eb239dbd03f6c467c0fdf7cdc75d6","git_blob":"5d87e4b97ae589f35d7debebc6d2ba0fb52cac86"}},"original_source_claim":{"kind":"CONSUMED_UNRUN_GAP_SOURCE_CLAIM","commit":"6b04cab1f751f6a49e1c7436c4ceb47dd62c029d","path":"research/checkpoints/owner-native-verification/claims/38c0d67d65a3d537bb38bf454f1844796390d28ad1ada32d50d46af4a679b85c.json","pin":{"bytes":8799,"sha256":"7fdb921d9764da1c090a28a2c23916a5ed52c95239803bc31b6e7a4558621ff6","git_blob":"317f3e3742daf40c9f3e5f6662164fdb69c4d496"},"creation_head":"6b04cab1f751f6a49e1c7436c4ceb47dd62c029d"},"original_public_receipt":{"commit":"4f10f72ff0f0ebd7c0857479c5d3f1342580e96e","path":"research/checkpoints/actual196-interior-explicit-nat-le-trans/source-only/original-run-53224913688/LEAN_VERIFICATION.redacted.json","pin":{"bytes":775110,"sha256":"f20bc8c0d9efa9577121c39a505ffdaf55bbd894b942821de3357bf107e48d4e","git_blob":"5de5f2583e260ea8c461699f5f3a65311bae2196"}},"continuation_claim_path":"research/checkpoints/owner-native-verification/continuations/38c0d67d65a3d537bb38bf454f1844796390d28ad1ada32d50d46af4a679b85c.json","original_target_status":"UNRUN","original_target_stages":0,"original_target_acceptances":0,"prior_whole_charge_ns":112038683262,"prior_whole_charge_seconds":"112.038683262","earlier_whole_charge_ns":240489576319,"all_prior_whole_charge_ns":352528259581,"cumulative_cap_ns":750000000000,"remaining_before_new_bootstrap_ns":397471740419,"original_claim_erased":false,"original_claim_reused":false,"automatic_refund":false,"maximum_continuations_for_this_source":1}''')
UNMEASURED_BOOTSTRAP_RESERVE_NS = 120000000000
BOOTSTRAP_RECOVERY = json.loads(r'''{"schema":"p196-one-zero-native-bootstrap-recovery-v1","ready":true,"original_run":53229931283,"original_job":164840368888,"original_head":"0066b81b5aeac1d39e2a64ae17a255939d5eb7dd","original_attempt":1,"selection":{"repository":"taco-jpg/p196-algorithm","repository_id":1417407400,"run":53229931283,"job":164840368888,"head":"0066b81b5aeac1d39e2a64ae17a255939d5eb7dd","attempt":1,"artifact_id":18437104814,"artifact_name":"p196-owner-manager-first-pair-source-seven-compatible-native-53229931283-1","archive_bytes":1036499,"archive_sha256":"9d3a694860cda479876eb0ee23fcfbb8062ddb5a4a296f001cfc4c8dcc5feb76","original_files":6,"activation_pin":{"bytes":42934,"sha256":"9b2c57eca00e8ffadb1c095a414cc2f5188ecf87116396f533189076308d5573","git_blob":"06cec9caf1deb96cbbbe2ac853520276ad275111"},"runner_pin":{"bytes":179609,"sha256":"44a4484183caa0cff579d13a67e662bf4a685bf87468fa993ee10e3048d6cf18","git_blob":"e234484f61fe2ee70ca0949f2c34646773220dee"},"workflow_sha256":"7ac6f8b9c6a22c5ae4f3f3a4bc4071532c00083566991d0f69aa94b40341dd0e","original_job_log":{"bytes":15770,"sha256":"0296e383a8d5da0a98823409f8d406cc39ca7c022df85f9f46f1bac50b1cfdf8","git_blob":"ef1d09941101f29abf52098312eab03750d4adee","already_fetched_once_by_root":true,"refetch_permitted":false}},"original_activation":{"commit":"0066b81b5aeac1d39e2a64ae17a255939d5eb7dd","path":"research/checkpoints/actual196-interior-source-nine-gap-unrun-continuation/bounded-profile/activations/321b4c9b370b034bf5f6c78aa5ebf783e5264ea2efecb88f3a179535bf405382.json","pin":{"bytes":42934,"sha256":"9b2c57eca00e8ffadb1c095a414cc2f5188ecf87116396f533189076308d5573","git_blob":"06cec9caf1deb96cbbbe2ac853520276ad275111"}},"bootstrap":{"commit":"7df94391b78dab70722caa3356fb2e13eaed6239","path":"research/checkpoints/actual196-interior-source-nine-gap-unrun-continuation/original-run-53229931283/data-recovered/control/BOOTSTRAP.json","pin":{"bytes":3220,"sha256":"eeb786e86b209b406a125065eebf368d326c191ca3a610c2ebb938f57196887b","git_blob":"e0817bf605e9eccae5f9c89431e69412138a3899"}},"data_result":{"commit":"7df94391b78dab70722caa3356fb2e13eaed6239","path":"research/checkpoints/actual196-interior-source-nine-gap-unrun-continuation/original-run-53229931283/data-recovered/RECOVERY_RESULT.json","pin":{"bytes":6863,"sha256":"dd69f5e52968f8885da0c632ec8e232cc69736164a1c77901fdbf33c96d9c863","git_blob":"e9789bcefe4dacaeb7b0fea106afc351e32cff98"}},"member_index":{"commit":"7df94391b78dab70722caa3356fb2e13eaed6239","path":"research/checkpoints/actual196-interior-source-nine-gap-unrun-continuation/original-run-53229931283/data-recovered/ORIGINAL_MEMBER_INDEX.json","pin":{"bytes":3585,"sha256":"9e0eec49d6b03b10d593826e53edb8bd8a61220b76c00792addc02f8e73d1d74","git_blob":"389a485e4b3c500ef047f455e4c0d32b3b4749da"}},"input_binding":{"commit":"7df94391b78dab70722caa3356fb2e13eaed6239","path":"research/checkpoints/actual196-interior-source-nine-gap-unrun-continuation/original-run-53229931283/data-recovered/ORIGINAL_INPUT_BINDING.json","pin":{"bytes":3647,"sha256":"c9684a18407e6597e7db605991ecf7105a96d7ca196aa01da7a5710c9a8883d9","git_blob":"7b2a3c5d92afdbffcbac8bc94f32c4d0b2469a78"}},"data_recovery_run":53231370757,"bootstrap_consumed_records":[{"commit":"0066b81b5aeac1d39e2a64ae17a255939d5eb7dd","path":"research/checkpoints/owner-native-verification/claims/1cd719f03896bd40c43fd2360d3298dda32556378655c5655ed0ec809d9e9879.json","kind":"CONSUMED_ZERO_NATIVE_INTERIOR_SOURCE_CLAIM","creation_head":"0066b81b5aeac1d39e2a64ae17a255939d5eb7dd","pin":{"bytes":14413,"sha256":"aa6fb1d148cabe6a03aa3451064f5ade96e4c4718d6d4a5db55d6903cb318610","git_blob":"555c4bc744d1611bf9502b075a00b9d78885af0d"}},{"commit":"0066b81b5aeac1d39e2a64ae17a255939d5eb7dd","path":"research/checkpoints/owner-native-verification/continuations/38c0d67d65a3d537bb38bf454f1844796390d28ad1ada32d50d46af4a679b85c.json","kind":"CONSUMED_ZERO_NATIVE_GAP_CONTINUATION","creation_head":"0066b81b5aeac1d39e2a64ae17a255939d5eb7dd","pin":{"bytes":14410,"sha256":"8459d749ab0d4c80ee29cf49e247a00fecb46458e153fa1ef7345e79c89d7f60","git_blob":"6894ce46c1139e8eae47b99a4519fd38b1bb375e"}}],"preserved_consumed_record_count":6,"recovery_claim_path":"research/checkpoints/owner-native-verification/bootstrap-recoveries/53229931283.json","maximum_bootstrap_recoveries":1,"source_order":["P196.Direct196Nongrowth.ThreeEntryElevenReturnInterior","P196.Actual196NongrowthAdjacency.SourceNineFourthGap"],"actual_bootstrap_charge_ns":null,"unmeasured_reserve_ns":120000000000,"measured_prior_charge_ns":352528259581,"cumulative_cap_ns":750000000000,"remaining_before_current_bootstrap_ns":277471740419,"refund":false,"c2_selected":false,"original_gap_maximum_continuations":1}''')
FINAL_RESERVE_NS = 30 * 10**9
CHUNK = 1024 * 1024

class VerificationError(RuntimeError):
    pass

class StoppedBySignal(VerificationError):
    pass

def require(ok, message):
    if not ok:
        raise VerificationError(message)

def sha_bytes(raw):
    return hashlib.sha256(raw).hexdigest()

def fingerprint(path):
    require(path.is_file() and not path.is_symlink(), "Expected regular file: " + str(path))
    before = path.stat()
    h = hashlib.sha256()
    count = 0
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(CHUNK), b""):
            h.update(chunk)
            count += len(chunk)
    after = path.stat()
    require((before.st_size, before.st_mtime_ns, before.st_ino) ==
            (after.st_size, after.st_mtime_ns, after.st_ino), "File changed during read")
    return {"bytes": count, "sha256": h.hexdigest(),
            "permissions": stat.S_IMODE(after.st_mode)}

def bind_raw(raw, pin, label):
    require(len(raw) == pin[0] and sha_bytes(raw) == pin[1], "Wrong exact bytes: " + label)

def bind_file(path, pin):
    got = fingerprint(path)
    require((got["bytes"], got["sha256"]) == pin, "Wrong file: " + str(path))
    return got

def atomic_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    raw = (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()
    temporary = path.with_name(path.name + ".partial")
    with temporary.open("wb") as f:
        f.write(raw)
        f.flush()
        os.fsync(f.fileno())
    os.replace(temporary, path)

def exact_write(path, raw, mode=0o644):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as f:
        f.write(raw)
        f.flush()
        os.fsync(f.fileno())
    os.chmod(path, mode)

def unique_json(raw):
    def hook(items):
        result = {}
        for key, value in items:
            require(key not in result, "Duplicate JSON key")
            result[key] = value
        return result
    return json.loads(raw, object_pairs_hook=hook)

def seconds(ns):
    return format(Decimal(ns) / Decimal(10**9), ".9f")

def safe_member(name):
    p = PurePosixPath(name)
    require(not p.is_absolute() and ".." not in p.parts, "Unsafe archive member")
    return p

def git_blob_sha1(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()

def module_path(name, suffix):
    require(isinstance(name, str) and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*", name),
            "Unsafe module identity")
    return Path(*name.split(".")).with_suffix(suffix)

def validate_closed_manifest(closure, custody):
    names = [row["module"] for row in TARGETS]
    require(closure.get("schema") == "p196-interior-source-nine-gap-fresh-pair201-closed-context-v1" and
            closure.get("complete") is True and closure.get("unresolved") == [],
            "Original accepted input projection is incomplete")
    require(closure.get("physical_custody_sha256") == PHYSICAL_CUSTODY[1] and
            closure.get("target_order") == names, "Wrong original custody or target order")
    recorded = custody["providers"]
    require(len(recorded) == 201 and len({row["module"] for row in recorded}) == 201,
            "Wrong exact accepted-provider count")
    original = {row["module"]: row for row in recorded}
    require(len(SELECTED_PROVIDERS) == 201 and len(set(SELECTED_PROVIDERS)) == 201 and
            set(SELECTED_PROVIDERS) == set(original), "Invalid fixed provider selection")
    require(not set(names) & set(original), "New target present among accepted providers")
    carriers = closure["objects"]
    require(len(carriers) == 201 and {row["module"] for row in carriers} == set(original),
            "Projected provider union changed")
    expected = {}
    for row in carriers:
        name = row["module"]
        module_path(name, ".olean")
        old = original[name]
        require(row["bytes"] == old["object"]["bytes"] and
                row["sha256"] == old["object"]["sha256"] and
                row["git_blob_sha1"] == old["object"]["git_blob"] and
                row["permissions"] == old["permissions"] and
                row["source"] == old["source"] and row["source_permissions"] == 0o444 and
                row["imports"] == old["imports"] and row["admission"] == old["original_authority"],
                "Provider differs from its original source/object/admission record")
        require(0 < row["bytes"] <= LIMITS["output_file_bytes"] and
                row["permissions"] in (0o444, 0o644) and row["admission"] and
                old["compile"] == 0 and old["replay"] == 0 and old["new_mathematical_credit"] == 0,
                "Provider execution or identity is not exact")
        expected[name] = row
    material = closure["materialization"]
    require(material["script"] == MATERIALIZER_PIN and material["inputs"] == MATERIALIZER_INPUTS,
            "Unreviewed data materializer or plan")
    require(material["statistics"]["providers"] == 201 and
            material["statistics"]["outputs"] == 402 and
            material["statistics"]["output_bytes"] == 112436756 and
            sum(row["bytes"] + row["source"]["bytes"] for row in carriers) == 112436756,
            "Exact original raw-role total changed")
    graph = closure["accepted_imports"]
    require(set(graph) == set(expected), "Accepted import graph incomplete")
    for name, imports in graph.items():
        require(imports == expected[name]["imports"] and len(imports) == len(set(imports)) and
                all(dep in set(expected) | {"Std"} for dep in imports),
                "Unresolved accepted-provider import")
    require(closure["graph"]["runtime_source_imports"] == {
        "Lean.PrivateName": {"path": "lib/lean/Lean/PrivateName.olean", "bytes": 84280,
          "sha256": "01331d62033f1a153ccfce0e26b19eec216989653b9170e09690f3f30017cd9e",
          "permissions": 0o644}}, "Unpinned additional runtime source import")
    target_map = {row["module"]: row for row in TARGETS}
    available = set(expected)
    for target in TARGETS:
        require(set(target["source_imports"]) <= available | {"Lean.PrivateName"}, "Target before its dependency")
        available.add(target["module"])
    visited, active = set(), set()
    def visit(name):
        if name in {"Std", "Lean.PrivateName"}:
            return
        require(name not in active, "Cyclic project import graph")
        if name in visited:
            return
        active.add(name)
        imports = graph[name] if name in graph else target_map[name]["source_imports"]
        for dependency in imports:
            visit(dependency)
        active.remove(name)
        visited.add(name)
    for name in names:
        visit(name)
    require(visited - set(names) == set(expected), "Union is not the exact reachable closure")
    return expected

def parse_queries(raw, expected):
    text = raw.decode("utf-8", errors="strict")
    require("\x00" not in text, "NUL in Lean output")
    require(not re.search(r"(?m)^.*\b(?:error|warning):", text),
            "Unexpected Lean diagnostic in successful query stage")
    expected = [tuple(item) for item in expected]
    aliases = {}
    for _, full in expected:
        for alias in (full, full.rsplit(".", 1)[-1]):
            require(alias not in aliases or aliases[alias] == full, "Ambiguous expected query spelling")
            aliases[alias] = full
    def canonical(name):
        return aliases.get(name, name)
    events = []
    ax = re.compile(r"(?m)^'([A-Za-z0-9_.]+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$")
    for match in ax.finditer(text):
        values = [x.strip() for x in (match.group(2) or "").split(",") if x.strip()]
        require(set(values) <= ALLOWED_AXIOMS, "Unapproved axiom in actual output")
        events.append({"kind": "axioms", "name": canonical(match.group(1)),
                       "axioms": values, "start": match.start(), "end": match.end()})
    check_names = []
    for kind, full in expected:
        if kind == "check":
            check_names.extend((full, full.rsplit(".", 1)[-1]))
    if check_names:
        check = re.compile(r"(?m)^(" + "|".join(re.escape(x) for x in sorted(set(check_names), key=len, reverse=True)) + r")(?=\s|:|\()")
        for match in check.finditer(text):
            events.append({"kind": "check", "name": canonical(match.group(1)),
                           "start": match.start(), "end": match.end()})
    events.sort(key=lambda row: row["start"])
    observed = [(row["kind"], row["name"]) for row in events]
    require(observed == expected, "Ordered full-query output mismatch: " + repr(observed))
    for index, row in enumerate(events):
        if row["kind"] == "check":
            end = events[index + 1]["start"] if index + 1 < len(events) else len(text)
            body = text[row["start"]:end].strip()
            require(":" in body and len(body) > len(row["name"].rsplit(".", 1)[-1]),
                    "Incomplete #check output")
            row["complete_type_output"] = body
    return {"status": "PASS_ALL_ORDERED_QUERIES", "events": events,
            "expected_output_count": len(expected),
            "raw_log_bytes": len(raw), "raw_log_sha256": sha_bytes(raw)}

class Run:
    def __init__(self, root, activation, bootstrap, closure, custody):
        self.root, self.evidence = root, root / "evidence"
        self.work = root / "work"
        self.work.mkdir(exist_ok=False)
        self.start_ns = bootstrap["started_monotonic_ns"]
        require(isinstance(self.start_ns, int) and self.start_ns <= time.monotonic_ns(),
                "Invalid bootstrap monotonic origin")
        self.activation, self.closure, self.custody = activation, closure, custody
        self.expected_providers = validate_closed_manifest(closure, custody)
        self.provider_paths, self.source_paths, self.runtime_records = [], [], []
        self.active_pid = None
        self.allowed_cpus = sorted(os.sched_getaffinity(0))
        require(self.allowed_cpus, "No allowed CPU")
        self.cpu = self.allowed_cpus[0]
        self.report = {
            "schema": "p196-manager-first-pair-source-seven-derived-native-result-v1", "status": "RUNNING",
            "target_order": [row["module"] for row in TARGETS],
            "modules": [{"module": row["module"], "status": "UNRUN", "accepted": False,
                         "source_query_count": len(row["source_queries"]),
                         "full_audit_query_count": len(row["audit_queries"]),
                         "full_literal_declarations": row["literal_declarations"]}
                        for row in TARGETS],
            "component_verified_prefix": [], "accepted_modules": [],
            "canonical_pool_admission": False,
            "github": {k: os.environ.get(k) for k in
                       ("GITHUB_REPOSITORY", "GITHUB_SHA", "GITHUB_REF_NAME",
                        "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_ACTOR", "GITHUB_ACTOR_ID",
                        "GITHUB_TRIGGERING_ACTOR", "GITHUB_REPOSITORY_ID", "GITHUB_WORKFLOW_SHA")},
            "activation_id": activation["activation_id"], "owner_authorization": activation["owner_authorization"],
            "prior_accounting": activation["prior_accounting"],
            "closed_manifest_pin": activation["closed_manifest_pin"],
            "limits": LIMITS, "job_timeout_minutes": 14,
            "runner_budget_seconds": 750, "finalization_reserve_seconds": 30,
            "carried_prior_charge_ns": CARRIED_PRIOR_CHARGE_NS,
            "prior_attempt_accounting": PRIOR_ATTEMPT_ACCOUNTING,
            "gap_unrun_continuation": GAP_UNRUN_CONTINUATION,
            "bootstrap_recovery": BOOTSTRAP_RECOVERY,
            "unmeasured_bootstrap_reserve_ns": UNMEASURED_BOOTSTRAP_RESERVE_NS,
            "bootstrap_reserve_is_measured_cost": False,
            "allowed_cpu_list_before": self.allowed_cpus, "selected_cpu": self.cpu,
            "stages": [], "downloads": [], "restored_accepted_objects": [],
            "provider_mode": "EXACT_ACCEPTED_OBJECT_BYTES_ONLY",
            "provider_reconstruction_attempts": 0,
            "provider_verification_is_repeated": False,
            "provider_mathematical_credit": 0,
            "old70705_status": "INTERRUPTED_UNKNOWN",
            "unknown_historical_remainder": "UNQUANTIFIED",
            "runner_started_unix_ns": time.time_ns()}
        self.save()

    def save(self):
        rows = self.report["stages"]
        self.report["controlled_subprocesses_started"] = sum(bool(r.get("started")) for r in rows)
        self.report["p196_verification_subprocesses_started"] = sum(
            bool(r.get("started")) and r["role"] in ("provider", "leaf") for r in rows)
        self.report["accepted_provider_stage_reruns_started"] = sum(
            bool(r.get("started")) and r["role"] == "provider" for r in rows)
        self.report["accepted_source_recompilations_started"] = sum(
            bool(r.get("started")) and r["role"] == "provider" and r["kind"] == "compile" for r in rows)
        self.report["accepted_provider_replays_started"] = sum(
            bool(r.get("started")) and r["role"] == "provider" and r["kind"] == "default_replay" for r in rows)
        self.report["process_count_scope"] = "Direct controlled subprocesses only; no historical or descendant process count inferred"
        self.report["current_runner_charge_ns"] = time.monotonic_ns() - self.start_ns
        self.report["current_runner_charge_seconds"] = seconds(self.report["current_runner_charge_ns"])
        self.report["fresh_pair_cumulative_charge_ns"] = CARRIED_PRIOR_CHARGE_NS + self.report["current_runner_charge_ns"]
        self.report["fresh_pair_cumulative_charge_seconds"] = seconds(self.report["fresh_pair_cumulative_charge_ns"])
        self.report["cumulative_budget_usage_ns"] = self.report["fresh_pair_cumulative_charge_ns"] + UNMEASURED_BOOTSTRAP_RESERVE_NS
        self.report["fresh_pair_remaining_ns"] = max(0, RUNNER_BUDGET_NS-self.report["cumulative_budget_usage_ns"])
        self.report["bootstrap_unknown_actual_cost_ns"] = None
        self.report["charge_scope"] = "From bootstrap monotonic start to this observation; final JSON write and artifact upload excluded"
        prior = self.activation["prior_accounting"]
        self.report["prior_consumed_seconds"] = None
        self.report["all_column50_seconds"] = None
        self.report["all_column50_known_lower_bound_seconds"] = format(
            Decimal(prior["all_column50_known_lower_bound_seconds"]) +
            Decimal(self.report["current_runner_charge_ns"]) / Decimal(10**9), "f")
        atomic_json(self.evidence / "LEAN_VERIFICATION.json", self.report)

    def remaining(self):
        return self.start_ns + RUNNER_BUDGET_NS - CARRIED_PRIOR_CHARGE_NS - UNMEASURED_BOOTSTRAP_RESERVE_NS - time.monotonic_ns()

    def check_authorization_deadline(self):
        require(int(time.time() * 1000) < self.activation["owner_authorization"]["expires_at_ms"],
                "Repository authorization expired before subprocess launch")

    def download(self, url, destination, max_bytes):
        require(url.startswith(("https://raw.githubusercontent.com/",
                                "https://github.com/leanprover/",
                                "https://codeload.github.com/leanprover/")),
                "Unexpected download origin")
        require(self.remaining() > FINAL_RESERVE_NS + 5 * 10**9, "No setup time remains")
        destination.parent.mkdir(parents=True, exist_ok=True)
        begin, wall = time.monotonic_ns(), time.time_ns()
        row = {"url": url, "destination": str(destination),
               "started_unix_ns": wall, "status": "INCOMPLETE",
               "open_attempts": []}
        self.report["downloads"].append(row)
        budget = self.report.setdefault("transport_rate_limit", {
            "policy": "HTTP429_RETRY_AFTER_BOUNDED_SAME_ORIGIN_V1",
            "maximum_retries": 2, "maximum_reserved_wait_ns": 90 * 10**9,
            "retries_started": 0, "reserved_wait_ns": 0, "actual_wait_ns": 0})
        try:
            while True:
                self.check_authorization_deadline()
                require(self.remaining() > FINAL_RESERVE_NS + 5 * 10**9,
                        "No setup time remains before download")
                timeout = max(1, min(60, int((self.remaining() - FINAL_RESERVE_NS) / 10**9)))
                request = urllib.request.Request(url, headers={"User-Agent": "P196-pinned-public-verification"})
                attempt = {"ordinal": len(row["open_attempts"]) + 1,
                           "started_unix_ns": time.time_ns(), "status": "OPENING"}
                row["open_attempts"].append(attempt)
                self.save()
                try:
                    response = urllib.request.urlopen(request, timeout=timeout)
                except urllib.error.HTTPError as error:
                    attempt.update({"status": "HTTP_ERROR", "http_status": error.code,
                                    "ended_unix_ns": time.time_ns()})
                    retry_after = error.headers.get("Retry-After") if error.headers is not None else None
                    attempt["retry_after"] = retry_after
                    error.close()
                    if error.code != 429 or budget["retries_started"] >= budget["maximum_retries"]:
                        raise
                    delay_seconds = 30 * (2 ** budget["retries_started"])
                    if retry_after is not None:
                        if re.fullmatch(r"[0-9]+", retry_after.strip()):
                            delay_seconds = max(delay_seconds, int(retry_after.strip()))
                            attempt["retry_after_parse"] = "DELTA_SECONDS"
                        else:
                            try:
                                date = email.utils.parsedate_to_datetime(retry_after)
                                if date.tzinfo is None:
                                    raise ValueError("Retry-After HTTP date lacks a timezone")
                                delay_seconds = max(delay_seconds, int(max(0.0, date.timestamp() - time.time())) + 1)
                                attempt["retry_after_parse"] = "HTTP_DATE_ROUNDED_UP"
                            except (TypeError, ValueError, OverflowError):
                                attempt["retry_after_parse"] = "INVALID_HEADER_FALLBACK_BACKOFF"
                    delay_ns = delay_seconds * 10**9
                    if (budget["reserved_wait_ns"] + delay_ns > budget["maximum_reserved_wait_ns"] or
                            self.remaining() <= FINAL_RESERVE_NS + delay_ns + 5 * 10**9):
                        attempt["retry_disposition"] = "NO_RETRY_INSUFFICIENT_CUMULATIVE_BUDGET"
                        raise
                    budget["retries_started"] += 1
                    budget["reserved_wait_ns"] += delay_ns
                    attempt["retry_disposition"] = "WAIT_THEN_SAME_URL_SAME_HEADERS"
                    attempt["reserved_delay_ns"] = delay_ns
                    wait_begin = time.monotonic_ns()
                    self.save()
                    try:
                        while time.monotonic_ns() - wait_begin < delay_ns:
                            self.check_authorization_deadline()
                            require(self.remaining() > FINAL_RESERVE_NS + 5 * 10**9,
                                    "Setup deadline reached while respecting Retry-After")
                            remaining_wait = delay_ns - (time.monotonic_ns() - wait_begin)
                            if remaining_wait > 0:
                                time.sleep(min(1.0, remaining_wait / 10**9))
                    finally:
                        actual_wait = time.monotonic_ns() - wait_begin
                        attempt["actual_wait_ns"] = actual_wait
                        budget["actual_wait_ns"] += actual_wait
                        self.save()
                    continue
                attempt.update({"status": "OPENED", "ended_unix_ns": time.time_ns()})
                break
            h, count = hashlib.sha256(), 0
            with response, destination.open("xb") as out:
                row["resolved_url"] = response.geturl()
                while True:
                    require(self.remaining() > FINAL_RESERVE_NS, "Setup cumulative deadline reached")
                    chunk = response.read(CHUNK)
                    if not chunk:
                        break
                    count += len(chunk)
                    require(count <= max_bytes, "Download exceeds declared size envelope")
                    out.write(chunk)
                    h.update(chunk)
                out.flush()
                os.fsync(out.fileno())
            row.update({"status": "COMPLETE", "bytes": count, "sha256": h.hexdigest()})
        finally:
            row["ended_unix_ns"] = time.time_ns()
            row["elapsed_ns"] = time.monotonic_ns() - begin
            self.save()
        return destination.read_bytes() if max_bytes <= 2 * CHUNK else None

    def native_environment(self, toolchain, objects):
        env = {key: os.environ[key] for key in ("HOME", "LANG", "LC_ALL", "TMPDIR", "TZ")
               if key in os.environ}
        env.update({"PATH": str(toolchain / "bin") + ":/usr/bin:/bin",
                    "LEAN_PATH": str(objects) + ":" + str(toolchain / "lib/lean"),
                    "LEAN_SYSROOT": str(toolchain),
                    "LD_LIBRARY_PATH": str(toolchain / "lib/lean"),
                    "LEAN_NUM_THREADS": "1", "NO_COLOR": "1", "TERM": "dumb",
                    "MAKEFLAGS": "-j1", "CMAKE_BUILD_PARALLEL_LEVEL": "1"})
        return env

    def stop_group(self, pid, sig):
        try:
            os.killpg(pid, sig)
            return True
        except ProcessLookupError:
            return False

    def stage(self, label, role, kind, command, cwd, env, queries=None, protected=None):
        self.check_authorization_deadline()
        available = self.remaining() - FINAL_RESERVE_NS
        require(available >= 2 * 10**9, "Insufficient cumulative budget for another subprocess")
        wall_ns = min(LIMITS["wall_seconds"] * 10**9, available)
        before = {str(p): fingerprint(p) for p in (protected or [])}
        row = {
            "label": label, "role": role, "kind": kind, "command": command,
            "cwd": str(cwd), "environment": {k: env.get(k) for k in
                ("PATH", "LEAN_PATH", "LEAN_SYSROOT", "LD_LIBRARY_PATH", "LEAN_NUM_THREADS",
                 "NO_COLOR", "TERM", "MAKEFLAGS", "CMAKE_BUILD_PARALLEL_LEVEL")},
            "effective_limits": {**LIMITS, "wall_seconds": seconds(wall_ns)},
            "selected_cpu": self.cpu, "started": False, "status": "INCOMPLETE",
            "protected_before": before, "returncode": None, "timed_out": False,
            "measured_wall_overrun": False, "output_limit_exceeded": False,
            "query_status": "NOT_EVALUATED",
            "effective_file_limit_bytes": (LIMITS["tooling_file_bytes"] if role == "tooling"
                                           else LIMITS["output_file_bytes"])}
        self.report["stages"].append(row)
        log = self.evidence / "logs" / (label + ".log")
        log.parent.mkdir(parents=True, exist_ok=True)
        begin, unix = time.monotonic_ns(), time.time_ns()
        row["launch_unix_ns"], row["launch_monotonic_ns"] = unix, begin
        self.save()
        def limits():
            os.setsid()
            os.sched_setaffinity(0, {self.cpu})
            resource.setrlimit(resource.RLIMIT_AS, (LIMITS["memory_bytes"], LIMITS["memory_bytes"]))
            resource.setrlimit(resource.RLIMIT_CPU, (600, 600))
            resource.setrlimit(resource.RLIMIT_STACK, (LIMITS["stack_bytes"], LIMITS["stack_bytes"]))
            resource.setrlimit(resource.RLIMIT_FSIZE,
                               (row["effective_file_limit_bytes"], row["effective_file_limit_bytes"]))
        proc, usage, status = None, None, None
        cleanup = []
        try:
            with log.open("xb") as output:
                proc = subprocess.Popen(command, cwd=cwd, env=env, stdout=output,
                                        stderr=subprocess.STDOUT, preexec_fn=limits)
                self.active_pid = proc.pid
                row["started"], row["pid"] = True, proc.pid
                self.save()
                deadline = begin + wall_ns
                while True:
                    pid, observed, measured = os.wait4(proc.pid, os.WNOHANG)
                    if pid:
                        status, usage = observed, measured
                        break
                    output_overrun = log.stat().st_size > LIMITS["output_file_bytes"]
                    if time.monotonic_ns() >= deadline or output_overrun:
                        row["timed_out"] = time.monotonic_ns() >= deadline
                        row["output_limit_exceeded"] = output_overrun
                        cleanup.append({"signal": "SIGTERM", "unix_ns": time.time_ns(),
                                        "sent": self.stop_group(proc.pid, signal.SIGTERM)})
                        grace = time.monotonic_ns() + 2 * 10**9
                        while time.monotonic_ns() < grace:
                            pid, observed, measured = os.wait4(proc.pid, os.WNOHANG)
                            if pid:
                                status, usage = observed, measured
                                break
                            time.sleep(0.02)
                        if status is None:
                            cleanup.append({"signal": "SIGKILL", "unix_ns": time.time_ns(),
                                            "sent": self.stop_group(proc.pid, signal.SIGKILL)})
                            _, status, usage = os.wait4(proc.pid, 0)
                        break
                    time.sleep(0.02)
                proc.returncode = os.waitstatus_to_exitcode(status)
                row["returncode"] = proc.returncode
                row["process_end_monotonic_ns"] = time.monotonic_ns()
                row["process_end_unix_ns"] = time.time_ns()
                row["wait_elapsed_ns"] = row["process_end_monotonic_ns"] - begin
                row["wait_elapsed_seconds"] = seconds(row["wait_elapsed_ns"])
                row["measured_wall_overrun"] = row["wait_elapsed_ns"] > wall_ns
                row["child_user_seconds"] = usage.ru_utime
                row["child_system_seconds"] = usage.ru_stime
                row["child_maxrss_kib"] = usage.ru_maxrss
                row["measured_cpu_overrun"] = usage.ru_utime + usage.ru_stime > 600
                output.flush()
                os.fsync(output.fileno())
        except BaseException as error:
            row["status"] = "FAILED_SUBPROCESS_EXCEPTION"
            row["exception_type"], row["exception"] = type(error).__name__, str(error)
            if proc is not None and proc.returncode is None:
                cleanup.append({"signal": "SIGKILL", "unix_ns": time.time_ns(),
                                "sent": self.stop_group(proc.pid, signal.SIGKILL)})
                try:
                    _, status, usage = os.wait4(proc.pid, 0)
                    proc.returncode = os.waitstatus_to_exitcode(status)
                    row["returncode"] = proc.returncode
                except ChildProcessError:
                    row["wait_recovery"] = "No waitable child; result not inferred"
            raise
        finally:
            if proc is not None:
                cleanup.append({"signal": "SIGKILL_REMAINING_GROUP", "unix_ns": time.time_ns(),
                                "sent": self.stop_group(proc.pid, signal.SIGKILL)})
            self.active_pid = None
            row["cleanup"] = cleanup
            row["terminal_observed_unix_ns"] = time.time_ns()
            row["stage_elapsed_ns"] = time.monotonic_ns() - begin
            row["stage_elapsed_seconds"] = seconds(row["stage_elapsed_ns"])
            if log.exists():
                row["log"] = {"path": str(log.relative_to(self.evidence)), **fingerprint(log)}
            row["protected_after"] = {str(p): fingerprint(p) for p in (protected or [])}
            row["protected_unchanged"] = row["protected_after"] == before
            atomic_json(self.evidence / "resources" / (label + ".json"), row)
            self.save()
        row["output_limit_exceeded"] = (row["output_limit_exceeded"] or
                                        log.stat().st_size > LIMITS["output_file_bytes"])
        rejection = []
        if row["returncode"] != 0:
            rejection.append("actual_nonzero_returncode")
        for key in ("timed_out", "measured_wall_overrun", "measured_cpu_overrun", "output_limit_exceeded"):
            if row[key]:
                rejection.append(key)
        if not row["protected_unchanged"]:
            rejection.append("protected_input_changed")
        if rejection:
            row["status"], row["rejection_reasons"] = "FAILED_ACTUAL_STAGE", rejection
            atomic_json(self.evidence / "resources" / (label + ".json"), row)
            self.save()
            raise VerificationError("Subprocess rejected; actual process result retained: " + label)
        if queries is not None:
            try:
                result = parse_queries(log.read_bytes(), queries)
            except BaseException as error:
                row["status"], row["query_status"] = "FAILED_QUERY_VALIDATION", "FAILED"
                row["query_error"] = str(error)
                atomic_json(self.evidence / "resources" / (label + ".json"), row)
                self.save()
                raise
            atomic_json(self.evidence / "queries" / (label + ".json"), result)
            row["query_status"] = result["status"]
            row["query_outputs"] = len(result["events"])
        row["status"] = "PASS"
        atomic_json(self.evidence / "resources" / (label + ".json"), row)
        self.save()
        return row

    def fetch_source(self, ref, path, destination, pin):
        require(re.fullmatch(r"[0-9a-f]{40}", ref), "Unpinned source commit")
        require(re.fullmatch(r"[A-Za-z0-9_./-]+", path) and ".." not in path,
                "Invalid source path")
        raw = self.download("https://raw.githubusercontent.com/" + REPOSITORY + "/" +
                            ref + "/" + path, destination, max(2 * CHUNK, pin[0]))
        if raw is None:
            raw = destination.read_bytes()
        bind_raw(raw, pin, path)
        return raw

    def restore_providers(self, objects):
        commit = os.environ["GITHUB_SHA"]
        input_root = self.work / "provider-data-inputs"
        input_root.mkdir()
        helper = input_root / "DATA_MATERIALIZER.py"
        raw = self.fetch_source(commit, PACKET + "/DATA_MATERIALIZER.py", helper,
                                (MATERIALIZER_PIN["bytes"], MATERIALIZER_PIN["sha256"]))
        require(git_blob_sha1(raw) == MATERIALIZER_PIN["git_blob"], "Materializer Git mismatch")
        os.chmod(helper, 0o444)
        protected = [helper]
        for name, pin in MATERIALIZER_INPUTS.items():
            destination = input_root / name
            raw = self.fetch_source(commit, PACKET + "/transport/" + name, destination,
                                    (pin["bytes"], pin["sha256"]))
            require(git_blob_sha1(raw) == pin["git_blob"], "Transport-plan Git mismatch")
            os.chmod(destination, 0o444)
            protected.append(destination)
        output_root = self.work / "original-provider-materialization"
        token = os.environ.get("P196_ARTIFACT_READ_TOKEN")
        require(isinstance(token, str) and token, "Original artifact read token unavailable")
        data_env = {key: os.environ[key] for key in ("HOME", "LANG", "LC_ALL", "TMPDIR", "TZ")
                    if key in os.environ}
        data_env.update({"PATH": "/usr/bin:/bin", "P196_ARTIFACT_READ_TOKEN": token,
                         "NO_COLOR": "1", "TERM": "dumb"})
        deadline = min(time.monotonic() + 600,
                       (self.start_ns + RUNNER_BUDGET_NS - CARRIED_PRIOR_CHARGE_NS - UNMEASURED_BOOTSTRAP_RESERVE_NS - FINAL_RESERVE_NS) / 10**9)
        self.stage("setup00_restore_original_provider_data", "tooling", "data_materialization",
                   [sys.executable, "-I", str(helper), "--inputs-root", str(input_root),
                    "--output-root", str(output_root), "--task-reference", self.activation["activation_id"],
                    "--started-monotonic", str(self.start_ns / 10**9),
                    "--deadline-monotonic", str(deadline)], self.work, data_env,
                   protected=protected)
        result_raw = (output_root / "evidence/RESULT.json").read_bytes()
        require(len(result_raw) <= 4 * CHUNK, "Data result is unbounded")
        result = unique_json(result_raw)
        require(result["status"] == "ALL_402_ORIGINAL_FILES_MATERIALIZED_DATA_ONLY" and
                result["provider_compile"] == result["provider_replay"] == result["native_calls"] == 0 and
                result["authority_granted"] is False and result["admission_granted"] is False and
                len(result["outputs"]) == 402 and len(result["resources"]) == 63 and
                len(result["containers"]) == 14 and result["plan_inputs"] == MATERIALIZER_INPUTS and
                result["source_script_identity"] == MATERIALIZER_PIN,
                "Original data restoration did not close exactly")
        for path in sorted((output_root / "evidence").rglob("*")):
            if path.is_file():
                require(not path.is_symlink(), "Symlink in materialization evidence")
                exact_write(self.evidence / "provider-materialization" /
                            path.relative_to(output_root / "evidence"), path.read_bytes(), 0o444)
        self.source_paths.extend(protected)
        self.report["restored_accepted_sources"] = []
        for record in self.closure["objects"]:
            module = record["module"]
            expected = self.expected_providers[module]
            source = output_root / "sources" / module_path(module, ".lean")
            source_pin = expected["source"]
            got_source = bind_file(source, (source_pin["bytes"], source_pin["sha256"]))
            require(got_source["permissions"] == 0o444 and
                    git_blob_sha1(source.read_bytes()) == source_pin["git_blob"],
                    "Original provider source binding changed")
            imports = re.findall(r"(?m)^import\s+(\S+)\s*$", source.read_text(encoding="utf-8"))
            require(imports == expected["imports"], "Original provider imports changed")
            self.source_paths.append(source)
            self.report["restored_accepted_sources"].append({
                "module": module, "source_path": str(source), **got_source,
                "git_blob_sha1": source_pin["git_blob"], "provider_compile_or_replay": False})
            original = output_root / "lib" / module_path(module, ".olean")
            bind_file(original, (expected["bytes"], expected["sha256"]))
            raw = original.read_bytes()
            require(git_blob_sha1(raw) == expected["git_blob_sha1"], "Original object Git mismatch")
            destination = objects / module_path(module, ".olean")
            exact_write(destination, raw, expected["permissions"])
            got = bind_file(destination, (expected["bytes"], expected["sha256"]))
            require(got["permissions"] == expected["permissions"], "Object execution mode changed")
            self.provider_paths.append(destination)
            self.report["restored_accepted_objects"].append({
                "module": module, "object_path": str(destination), **got,
                "git_blob_sha1": expected["git_blob_sha1"], "encoding": "EXACT_PROJECTED_DATA_ONLY",
                "parts": [], "admission": record["admission"], "provider_compile_or_replay": False})
        require(len(self.provider_paths) == 201 and
                len(self.report["restored_accepted_sources"]) == 201, "Original roles did not restore")
        self.report["materialization_result"] = {
            "bytes": len(result_raw), "sha256": sha_bytes(result_raw),
            "git_blob_sha1": git_blob_sha1(result_raw), "native_calls": 0}
        atomic_json(self.evidence / "RESTORED_ACCEPTED_OBJECTS.json", self.report["restored_accepted_objects"])
        atomic_json(self.evidence / "RESTORED_ACCEPTED_SOURCES.json", self.report["restored_accepted_sources"])
        self.save()

    def execute(self):
        commit = os.environ["GITHUB_SHA"]
        source_root = self.work / "source"
        objects = self.work / "objects"
        source_root.mkdir()
        objects.mkdir()
        for spec in TARGETS:
            for kind, suffix in (("source", ".lean"), ("audit", "Audit.lean")):
                source_module = spec["module"] + ("Audit" if kind == "audit" else "")
                destination = source_root / module_path(source_module, ".lean")
                raw = self.fetch_source(commit, PACKET + "/source/" + spec["module"] + suffix + ".txt",
                                        destination, tuple(spec[kind + "_pin"]))
                require(git_blob_sha1(raw) == spec[kind + "_git_sha1"], "Source Git pin changed")
                text = raw.decode("utf-8", errors="strict")
                require([line for line in text.splitlines() if line.lstrip().startswith("#")] ==
                        spec[kind + "_commands"], "Changed exact query-command inventory")
                require(re.findall(r"(?m)^import\s+([A-Za-z0-9_.]+)\s*$", text) ==
                        spec[kind + "_imports"], "Changed source or literal-audit imports")
                if kind == "audit":
                    require(len(re.findall(r"(?m)^(?:theorem|example)\s+(?:literal_[A-Za-z0-9_]+)?", text)) ==
                            spec["literal_declarations"], "Changed full literal declaration count")
                os.chmod(destination, 0o444)
                exact_write(self.evidence / "source" / (spec["module"] + suffix), raw)
                self.source_paths.append(destination)
        pins_path = self.work / "STANDARD_LIBRARY_PINS.json"
        pins_raw = self.fetch_source(commit, PACKET + "/STANDARD_LIBRARY_PINS.json",
                                    pins_path, STANDARD_PINS)
        exact_write(self.evidence / "source/STANDARD_LIBRARY_PINS.json", pins_raw)
        self.restore_providers(objects)
        toolchain, checker_root = self.work / "toolchain", self.work / "checker"
        toolchain.mkdir()
        checker_root.mkdir()
        lean_archive = self.work / "lean-4.19.0-linux.tar.zst"
        self.download("https://github.com/leanprover/lean4/releases/download/v4.19.0/lean-4.19.0-linux.tar.zst",
                      lean_archive, 700 * CHUNK)
        env = self.native_environment(toolchain, objects)
        self.stage("setup01_unpack_lean", "tooling", "unpack",
                   ["/usr/bin/tar", "--zstd", "-xf", str(lean_archive),
                    "--strip-components=1", "-C", str(toolchain)],
                   self.work, env)
        lean = toolchain / "bin/lean"
        require(fingerprint(lean)["sha256"] == LEAN_SHA, "Pinned Lean executable mismatch")
        for library, size, sha in [
            ("libleanshared.so", 153918616, "2ab605c74c78f9ba4431a7b5305a4b28a9071d8a826f223eb14fe5530f78e14d"),
            ("libleanshared_1.so", 6120, "44bc5837306f8e24a5db0db56d56ca3114415bd65e3b107426d3c93e21d20098"),
            ("libInit_shared.so", 6120, "44bc5837306f8e24a5db0db56d56ca3114415bd65e3b107426d3c93e21d20098")]:
            bind_file(toolchain / "lib/lean" / library, (size, sha))
        checker_archive = self.work / "lean4checker.tar.gz"
        self.download("https://codeload.github.com/leanprover/lean4checker/tar.gz/" + CHECKER_REF,
                      checker_archive, 64 * CHUNK)
        with tarfile.open(checker_archive, "r:gz") as tar:
            for member in tar:
                parts = safe_member(member.name).parts
                require(parts and parts[0] == "lean4checker-" + CHECKER_REF,
                        "Checker source archive prefix differs from pinned commit")
                require(not member.issym() and not member.islnk() and
                        (member.isdir() or member.isfile()), "Unexpected checker source member")
                if len(parts) == 1:
                    continue
                dst = checker_root.joinpath(*parts[1:])
                if member.isdir():
                    dst.mkdir(parents=True, exist_ok=True)
                else:
                    inp = tar.extractfile(member)
                    require(inp is not None, "Missing checker source bytes")
                    with inp:
                        exact_write(dst, inp.read(), member.mode & 0o777)
        require((checker_root / "lean-toolchain").read_text().strip() ==
                "leanprover/lean4:v4.19.0", "Checker toolchain mismatch")
        self.stage("setup02_build_official_checker", "tooling", "build_checker",
                   [str(toolchain / "bin/lake"), "build", "Lean4Checker", "lean4checker"],
                   checker_root, env)
        checker = checker_root / ".lake/build/bin/lean4checker"
        require(checker.is_file(), "Official checker did not build")
        standard_pins = unique_json(pins_raw)["files"]
        require(len(standard_pins) == 1471, "Wrong standard-library inventory size")
        observed_runtime = []
        for row in standard_pins:
            safe_member(row["path"])
            path = toolchain / row["path"]
            got = bind_file(path, (row["bytes"], row["sha256"]))
            require(got["permissions"] == row["permissions"], "Standard input permissions changed")
            observed_runtime.append({"path": str(path), **got})
        require(len({row["path"] for row in observed_runtime}) == 1471,
                "Duplicate standard input")
        for path in (lean, checker, toolchain / "lib/lean/libleanshared.so",
                     toolchain / "lib/lean/libleanshared_1.so", toolchain / "lib/lean/libInit_shared.so"):
            observed_runtime.append({"path": str(path), **fingerprint(path)})
        atomic_json(self.evidence / "RUNTIME_BINDINGS.json", {
            "toolchain": "leanprover/lean4:v4.19.0", "checker_source_commit": CHECKER_REF,
            "checker_build_status": "PASS_OFFICIAL_SOURCE_BUILD",
            "historical_checker_binary_equality_required": False,
            "records": observed_runtime})
        self.report["runtime_inputs"] = len(observed_runtime)
        self.report["checker_object"] = fingerprint(checker)
        self.runtime_records = observed_runtime
        common = [str(lean), "-j1", "-s65536", "-DElab.async=false"]
        strict = [*common, "-DwarningAsError=true", "-DautoImplicit=false"]
        native_paths = [lean, checker, toolchain / "lib/lean/libleanshared.so",
                        toolchain / "lib/lean/libleanshared_1.so",
                        toolchain / "lib/lean/libInit_shared.so"]
        verified_paths = []
        for index, spec in enumerate(TARGETS):
            module = spec["module"]
            component = self.report["modules"][index]
            component["status"] = "RUNNING"
            component["stage_offset"] = len(self.report["stages"])
            target = objects / module_path(module, ".olean")
            base = f"{index + 1:02d}_" + module
            protected = [*self.source_paths, *self.provider_paths, *native_paths, *verified_paths]
            self.save()
            try:
                self.stage(base + "_compile", "leaf", "compile",
                           [*strict, "-o", str(target), str(module_path(module, ".lean"))],
                           source_root, env, spec["source_queries"], protected)
                require(target.is_file() and not target.is_symlink(),
                        "New target compilation produced no regular object")
                pin = fingerprint(target)
                component["compiled_object"] = pin
                self.stage(base + "_default_same_object_replay", "leaf", "default_replay",
                           [str(checker), module], source_root, env,
                           protected=[*protected, target])
                require(fingerprint(target) == pin, "New object changed after default replay")
                self.stage(base + "_full_literal_audit", "leaf", "full_literal_audit",
                           [*strict, str(module_path(module + "Audit", ".lean"))], source_root, env,
                           spec["audit_queries"], [*protected, target])
                require(fingerprint(target) == pin, "New object changed after full literal audit")
                component["status"] = "THREEPASS_PENDING_FINAL_INPUT_BINDINGS"
                component["source_query_outputs"] = len(spec["source_queries"])
                component["audit_query_outputs"] = len(spec["audit_queries"])
                self.report["component_verified_prefix"].append(module)
                verified_paths.append(target)
                exact_write(self.evidence / "objects" / module_path(module, ".olean"),
                            target.read_bytes(), pin["permissions"])
                self.save()
            except BaseException as error:
                component["status"] = "FAILED_PARTIAL_COMPONENT_NOT_ACCEPTED"
                component["failure_type"], component["failure"] = type(error).__name__, str(error)
                self.save()
                raise
        self.report["status"] = "CORE_VERIFIED_PENDING_FINAL_BINDINGS"
        self.save()

    def finalize(self):
        integrity_errors = []
        try:
            if self.runtime_records:
                for row in self.runtime_records:
                    got = fingerprint(Path(row["path"]))
                    if got != {key: row[key] for key in ("bytes", "sha256", "permissions")}:
                        integrity_errors.append("runtime_changed:" + row["path"])
                self.report["runtime_inputs_unchanged"] = not integrity_errors
            else:
                self.report["runtime_inputs_unchanged"] = None
            for row in self.report["restored_accepted_objects"]:
                got = fingerprint(Path(row["object_path"]))
                if got != {key: row[key] for key in ("bytes", "sha256", "permissions")}:
                    integrity_errors.append("provider_changed:" + row["module"])
            for row in self.report.get("restored_accepted_sources", []):
                got = fingerprint(Path(row["source_path"]))
                if got != {key: row[key] for key in ("bytes", "sha256", "permissions")}:
                    integrity_errors.append("provider_source_changed:" + row["module"])
            for spec in TARGETS:
                for kind, suffix in (("source", ".lean"), ("audit", "Audit.lean")):
                    got = bind_file(self.work / "source" / module_path(
                                        spec["module"] + ("Audit" if kind == "audit" else ""), ".lean"),
                                    tuple(spec[kind + "_pin"]))
                    if got["permissions"] != 0o444:
                        integrity_errors.append("source_mode_changed:" + spec["module"] + suffix)
            generated = []
            for spec in TARGETS:
                module = spec["module"]
                source = self.work / "objects" / module_path(module, ".olean")
                if source.exists():
                    target = self.evidence / "objects" / module_path(module, ".olean")
                    pin = fingerprint(source)
                    if target.exists():
                        if fingerprint(target) != pin:
                            integrity_errors.append("archived_new_object_changed:" + module)
                    else:
                        exact_write(target, source.read_bytes(), pin["permissions"])
                    generated.append({"module": module, "path": str(target.relative_to(self.evidence)),
                                      **fingerprint(target)})
            self.report["generated_objects_preserved"] = generated
        except BaseException as error:
            integrity_errors.append(type(error).__name__ + ":" + str(error))
        self.report["final_input_integrity_errors"] = integrity_errors
        prefix = self.report["component_verified_prefix"]
        final_ok = (not integrity_errors and self.report["runtime_inputs_unchanged"] is True and
                    len(self.report["restored_accepted_objects"]) == 201 and
                    len(self.report.get("restored_accepted_sources", [])) == 201)
        self.report["accepted_modules"] = list(prefix) if final_ok else []
        admitted = set(self.report["accepted_modules"])
        for component in self.report["modules"]:
            component["accepted"] = component["module"] in admitted
            if component["accepted"]:
                component["status"] = "PASS_COMPILE_DEFAULT_REPLAY_FULL_LITERAL_AUDIT"
            elif component["module"] in prefix:
                component["status"] = "THREEPASS_REJECTED_FINAL_INPUT_BINDINGS"
        for record in self.report.get("generated_objects_preserved", []):
            record["component_accepted"] = record["module"] in admitted
        self.report["status"] = ("PASS_MANAGER_FIRST_PAIR_THREE_GATES" if len(admitted) == 2 else
                                 "FAILED_PARTIAL_" + str(len(admitted)) + "_ADMITTED")
        self.report["canonical_pool_admission"] = False
        self.report["terminal_observed_unix_ns"] = time.time_ns()
        self.save()
        return len(admitted) == 2

def validate_prior_attempt_accounting(activation, head, prep, fetch_authority):
    data = PRIOR_ATTEMPT_ACCOUNTING
    require(data["ready"] is True and data["status"] == "EXACT_THREE_ORIGINAL_WHOLE_CHARGES_BOUND" and
            type(CARRIED_PRIOR_CHARGE_NS) is int and CARRIED_PRIOR_CHARGE_NS > 0,
            "Original whole-charge recovery is incomplete")
    require(activation.get("prior_attempt_accounting") == data and
            data["cumulative_cap_ns"] == RUNNER_BUDGET_NS and
            data["prior_total_charge_ns"] == CARRIED_PRIOR_CHARGE_NS and
            data["remaining_before_new_bootstrap_ns"] == RUNNER_BUDGET_NS-CARRIED_PRIOR_CHARGE_NS and
            data["refund"] is False and data["c2_selected"] is False and
            data["unrun_continuation_reused"] is False and data["gap_source_claim_reused"] is False,
            "Prior accounting or excluded C2 scope changed")
    c2 = "P196.Direct196Nongrowth.ThreeEntryElevenReturnSecondHighModel"
    require(c2 not in [r["module"] for r in TARGETS] and "unrun_continuation" not in activation,
            "No C2 target or new C2 continuation is permitted")
    require([(r["run"], r["head"]) for r in data["original_attempts"]] == [
        (53212731435, "5e757ae009f0f5c57d323a5d7763fa7848aa67c7"),
        (53219270295, "3e7d47acd1a300b7450d6c0be495cd3c64c7ff46"),
        (53224913688, "6b04cab1f751f6a49e1c7436c4ceb47dd62c029d")],
        "Different original attempts supplied")
    api = "https://api.github.com/repos/" + REPOSITORY
    raw_base = "https://raw.githubusercontent.com/" + REPOSITORY + "/"
    receipts, bound = [], []
    for row in data["original_attempts"]:
        location = row["receipt"]
        require(re.fullmatch(r"[0-9a-f]{40}", location["commit"]) and
                re.fullmatch(r"[A-Za-z0-9_./-]+", location["path"]) and ".." not in location["path"],
                "Original receipt locator is not immutable")
        raw = fetch_authority(raw_base + location["commit"] + "/" + location["path"], 2*CHUNK)
        p = location["pin"]
        require(len(raw) == p["bytes"] and sha_bytes(raw) == p["sha256"] and git_blob_sha1(raw) == p["git_blob"],
                "Complete original public receipt changed")
        receipt = unique_json(raw)
        original = unique_json(fetch_authority(api + "/actions/runs/" + str(row["run"]), 2*CHUNK))
        require(original["id"] == row["run"] and original["head_sha"] == row["head"] and
                original["run_attempt"] == row["attempt"] == 1 and original["status"] == "completed" and
                original["conclusion"] == "failure" and original["repository"]["full_name"] == REPOSITORY,
                "Original attempt is not the exact closed failed run")
        gh = receipt["github"]
        require(gh["GITHUB_REPOSITORY"] == REPOSITORY and gh["GITHUB_RUN_ID"] == str(row["run"]) and
                gh["GITHUB_SHA"] == row["head"] and gh["GITHUB_RUN_ATTEMPT"] == "1",
                "Original receipt run identity differs")
        unrun_module = c2 if row["run"] != 53224913688 else "P196.Actual196NongrowthAdjacency.SourceNineFourthGap"
        require(row["target_order"] == ["P196.Direct196Nongrowth.ThreeEntryElevenReturnInterior", unrun_module],
                "Original target-order qualification changed")
        require(receipt["status"] == "FAILED_PARTIAL_0_ADMITTED" and
                receipt["accepted_modules"] == receipt["component_verified_prefix"] == [] and
                receipt["canonical_pool_admission"] is False and receipt["target_order"] ==
                row["target_order"] and
                len(receipt["modules"]) == 2 and receipt["modules"][1]["module"] == unrun_module and
                receipt["modules"][1]["status"] == "UNRUN" and receipt["modules"][1]["accepted"] is False,
                "Original zero-admission or C2 UNRUN record changed")
        require(all(unrun_module not in s["label"] and unrun_module not in " ".join(s["command"])
                    for s in receipt["stages"]) and
                not any(o["module"] == unrun_module for o in receipt["generated_objects_preserved"]) and
                all(receipt[k] == 0 for k in ("accepted_provider_stage_reruns_started",
                    "accepted_provider_replays_started", "accepted_source_recompilations_started",
                    "provider_reconstruction_attempts")) and receipt["provider_verification_is_repeated"] is False,
                "Original C2 or provider execution cannot be treated as unused")
        charge = receipt["current_runner_charge_ns"]
        require(type(charge) is int and charge > 0 and charge == row["whole_charge_ns"] and
                receipt["current_runner_charge_seconds"] == row["whole_charge_seconds"] == seconds(charge) and
                receipt["runner_budget_seconds"] == 750 and receipt["final_input_integrity_errors"] == [] and
                receipt["runtime_inputs_unchanged"] is True and type(receipt["terminal_observed_unix_ns"]) is int,
                "Original whole charge or final receipt is incomplete")
        receipts.append(receipt)
        bound.append({"run": row["run"], "head": row["head"], "receipt": p,
                      "whole_charge_ns": charge, "unrun_module": unrun_module,
                      "unrun_status": "UNRUN", "unrun_stages": 0})
    require(receipts[0]["current_runner_charge_ns"] == 113860630803 and
            CARRIED_PRIOR_CHARGE_NS == sum(r["current_runner_charge_ns"] for r in receipts) and
            receipts[1]["unrun_continuation_prior_charge_ns"] == 113860630803 and
            receipts[1]["current_runner_charge_ns"] == 126628945516 and
            receipts[1]["continuation_cumulative_charge_ns"] == 240489576319 and
            receipts[1]["continuation_remaining_ns"] == 509510423681 and
            receipts[2]["current_runner_charge_ns"] == 112038683262 and
            receipts[2]["carried_prior_charge_ns"] == 240489576319 and
            receipts[2]["fresh_pair_cumulative_charge_ns"] == CARRIED_PRIOR_CHARGE_NS and
            receipts[2]["fresh_pair_remaining_ns"] == max(0, RUNNER_BUDGET_NS-CARRIED_PRIOR_CHARGE_NS) and
            0 < CARRIED_PRIOR_CHARGE_NS < RUNNER_BUDGET_NS-FINAL_RESERVE_NS,
            "Original cumulative budget was reset, refunded, or exhausted")
    records = data["preserved_c2_records"] + data["preserved_fresh_pair_records"]
    require([r["path"] for r in records] == [
        "research/checkpoints/owner-native-verification/claims/796c8cdbd62e1dbc9882beab1083cfba245f807181e89bdb67273a37cc2725b6.json",
        "research/checkpoints/owner-native-verification/continuations/796c8cdbd62e1dbc9882beab1083cfba245f807181e89bdb67273a37cc2725b6.json",
        "research/checkpoints/owner-native-verification/claims/75bc126df52ec85da06cb728f0b936b2cb963bc1a263492daafb64d94e7722f8.json",
        "research/checkpoints/owner-native-verification/claims/38c0d67d65a3d537bb38bf454f1844796390d28ad1ada32d50d46af4a679b85c.json"],
        "Original C2 record selection changed")
    for record in records:
        require(record["commit"] == record["creation_head"] and
                re.fullmatch(r"[0-9a-f]{40}", record["commit"]),
                "Consumed record lacks its immutable creation identity")
        old = fetch_authority(raw_base + record["commit"] + "/" + record["path"], 65536)
        current = fetch_authority(raw_base + prep + "/" + record["path"], 65536)
        current_head = fetch_authority(raw_base + head + "/" + record["path"], 65536)
        require(old == current == current_head and len(current) == record["pin"]["bytes"] and
                sha_bytes(current) == record["pin"]["sha256"] and
                git_blob_sha1(current) == record["pin"]["git_blob"], "Original C2 record changed")
        history = unique_json(fetch_authority(api + "/commits?sha=" + head +
                                             "&path=" + record["path"] + "&per_page=2", 2*CHUNK))
        require(isinstance(history, list) and len(history) == 1 and
                history[0]["sha"] == record["creation_head"], "Original C2 record history changed")
    summary = {"status": "EXACT_THREE_PRIOR_ATTEMPTS_AND_FOUR_CONSUMED_RECORDS_PRESERVED",
               "original_attempts": bound, "prior_total_charge_ns": CARRIED_PRIOR_CHARGE_NS,
               "remaining_before_new_bootstrap_ns": RUNNER_BUDGET_NS-CARRIED_PRIOR_CHARGE_NS,
               "preserved_records": records, "refund": False, "c2_selected": False,
               "fresh_interior_and_distinct_unrun_gap_continuation": True}
    # Full old receipts stay validation inputs only; no old continuation/prose enters the report.
    return summary, receipts[-1], original, unique_json(old)

def validate_gap_unrun_evidence(activation, receipt, old_claim, old_activation, old_run):
    c = GAP_UNRUN_CONTINUATION
    require(activation.get("gap_unrun_continuation") == c,
            "Missing exact separately reviewed UNRUN continuation")
    require([t["module"] for t in TARGETS] == [
        "P196.Direct196Nongrowth.ThreeEntryElevenReturnInterior", c["module"]] and
        TARGETS[0]["source_git_sha1"] == "9ea587722abffa7e0fed7694aa089388f8a2e30e" and
        TARGETS[0]["audit_git_sha1"] == "3bf7cd56062ee39756fc6a3224881656347e0ae6" and
        TARGETS[1]["source_git_sha1"] == "60c8d5a376f0d72824e22ddd1c492de51e4371a8" and
        TARGETS[1]["audit_git_sha1"] == "dd5718172bf37d31b58d9f2b54159addbcd3a0db",
        "Continuation changed the untouched Gap source or repeated failed Interior")
    require(old_run["id"] == c["original_run"] and
        old_run["head_sha"] == c["original_head"] and old_run["run_attempt"] == 1 and
        old_run["status"] == "completed" and old_run["conclusion"] == "failure" and
        old_run["event"] == "push",
        "Original run is not the exact closed failed original attempt")
    gh = receipt["github"]
    require(gh["GITHUB_RUN_ID"] == str(c["original_run"]) and
        gh["GITHUB_SHA"] == c["original_head"] and gh["GITHUB_RUN_ATTEMPT"] == "1" and
        gh["GITHUB_REPOSITORY"] == REPOSITORY and gh["GITHUB_ACTOR"] == "sodium-qed" and
        gh["GITHUB_ACTOR_ID"] == "128518157",
        "Original receipt does not bind the original authenticated run")
    require(receipt["status"] == "FAILED_PARTIAL_0_ADMITTED" and
        receipt["accepted_modules"] == [] and receipt["component_verified_prefix"] == [] and
        receipt["generated_objects_preserved"] == [] and
        receipt["canonical_pool_admission"] is False,
        "Original attempt contains an admission or generated accepted object")
    require(receipt["target_order"] == [t["module"] for t in TARGETS] and
        len(receipt["modules"]) == 2 and
        receipt["modules"][0]["status"] == "FAILED_PARTIAL_COMPONENT_NOT_ACCEPTED" and
        receipt["modules"][0]["accepted"] is False and
        receipt["modules"][1]["module"] == c["module"] and
        receipt["modules"][1]["status"] == "UNRUN" and
        receipt["modules"][1]["accepted"] is False,
        "Gap was not wholly unrun in the original attempt")
    stages = receipt["stages"]
    require(len(stages) == 4 and
        [s["label"] for s in stages] == [
            "setup00_restore_original_provider_data", "setup01_unpack_lean",
            "setup02_build_official_checker",
            "01_P196.Direct196Nongrowth.ThreeEntryElevenReturnInterior_compile"] and
        all(s["protected_unchanged"] is True for s in stages) and
        stages[-1]["status"] == "FAILED_ACTUAL_STAGE" and
        stages[-1]["kind"] == "compile" and stages[-1]["returncode"] == 1 and
        receipt["p196_verification_subprocesses_started"] == 1 and
        all(c["module"] not in " ".join(s["command"]) for s in stages),
        "Original execution includes Gap or differs from its complete failed prefix")
    require(receipt["accepted_source_recompilations_started"] == 0 and
        receipt["accepted_provider_replays_started"] == 0 and
        receipt["accepted_provider_stage_reruns_started"] == 0 and
        len(receipt["restored_accepted_sources"]) == 201 and
        len(receipt["restored_accepted_objects"]) == 201 and
        receipt["runtime_inputs_unchanged"] is True and
        receipt["final_input_integrity_errors"] == [],
        "Original provider/runtime final bindings differ")
    require(type(receipt["current_runner_charge_ns"]) is int and
        receipt["current_runner_charge_ns"] == c["prior_whole_charge_ns"] == 112038683262 and
        receipt["current_runner_charge_seconds"] == c["prior_whole_charge_seconds"] == "112.038683262" and
        receipt["carried_prior_charge_ns"] == c["earlier_whole_charge_ns"] == 240489576319 and
        receipt["fresh_pair_cumulative_charge_ns"] == c["all_prior_whole_charge_ns"] ==
            CARRIED_PRIOR_CHARGE_NS == 352528259581 and
        receipt["fresh_pair_remaining_ns"] == c["remaining_before_new_bootstrap_ns"] == 397471740419 and
        receipt["runner_budget_seconds"] == 750 and
        c["cumulative_cap_ns"] == RUNNER_BUDGET_NS and
        c["remaining_before_new_bootstrap_ns"] == RUNNER_BUDGET_NS-CARRIED_PRIOR_CHARGE_NS and
        c["original_target_status"] == "UNRUN" and
        c["original_target_stages"] == c["original_target_acceptances"] == 0 and
        c["original_claim_erased"] is False and c["original_claim_reused"] is False and
        c["automatic_refund"] is False and c["maximum_continuations_for_this_source"] == 1,
        "Original whole charge or cumulative envelope differs")
    require(old_activation["activation_id"] == c["original_activation_id"] and
        old_activation["target_order"] == receipt["target_order"] and
        old_activation["owner_authorization"]["claim_paths"][1] ==
            c["original_source_claim"]["path"] and
        old_claim["activation_id"] == c["original_activation_id"] and
        old_claim["schema"] == "p196-github-owner-consumed-source-attempt-v1" and
        old_claim["status"] == "CONSUMED_FOR_ONE_NATIVE_ATTEMPT" and
        old_claim["writer"] == {"login": "sodium-qed", "id": 128518157} and
        old_claim["bootstrap_failure_refunds_attempt"] is False,
        "Original immutable consumed claim or activation differs")
    for key in ("module", "source_pin", "source_git_sha1", "audit_pin", "audit_git_sha1"):
        require(old_claim["contract"][key] == TARGETS[1][key],
                "Continuation changed a claimed Gap input")
    require(old_claim["activation"] == {
        "bytes": c["original_activation"]["pin"]["bytes"],
        "sha256": c["original_activation"]["pin"]["sha256"],
        "git_blob_sha1": c["original_activation"]["pin"]["git_blob"]},
        "Original consumed claim lost its activation binding")
    reconciled = [row for row in activation["prior_accounting"]["unique_native_reconciliations"]
                  if row.get("run") == c["original_run"]]
    require(len(reconciled) == 1 and
        reconciled[0]["whole_charge_added_once"] == c["prior_whole_charge_seconds"] and
        Decimal(activation["prior_accounting"]["all_column50_known_lower_bound_seconds"]) >=
            Decimal(receipt["all_column50_known_lower_bound_seconds"]),
        "Original charge was dropped, duplicated or refunded")
    return {"status": "PASS_ORIGINAL_GAP_ZERO_STAGES_AND_IMMUTABLE_THREE_CHARGES",
            "run": c["original_run"], "head": c["original_head"],
            "prior_whole_charge_ns": c["prior_whole_charge_ns"],
            "all_prior_whole_charge_ns": CARRIED_PRIOR_CHARGE_NS,
            "cumulative_cap_ns": RUNNER_BUDGET_NS,
            "remaining_before_new_bootstrap_ns": RUNNER_BUDGET_NS-CARRIED_PRIOR_CHARGE_NS,
            "original_claim_immutable": True, "automatic_refund": False}

def validate_bootstrap_recovery(activation, head, prep, fetch_authority):
    b = BOOTSTRAP_RECOVERY
    require(b["ready"] is True and activation.get("bootstrap_recovery") == b and
            b["original_run"] == 53229931283 and b["original_job"] == 164840368888 and
            b["original_head"] == "0066b81b5aeac1d39e2a64ae17a255939d5eb7dd" and
            b["original_attempt"] == 1 and b["maximum_bootstrap_recoveries"] == 1 and
            b["actual_bootstrap_charge_ns"] is None and
            b["unmeasured_reserve_ns"] == UNMEASURED_BOOTSTRAP_RESERVE_NS == 120000000000 and
            b["measured_prior_charge_ns"] == CARRIED_PRIOR_CHARGE_NS == 352528259581 and
            b["cumulative_cap_ns"] == RUNNER_BUDGET_NS == 750000000000 and
            b["remaining_before_current_bootstrap_ns"] ==
            RUNNER_BUDGET_NS-CARRIED_PRIOR_CHARGE_NS-UNMEASURED_BOOTSTRAP_RESERVE_NS ==
            277471740419 and b["refund"] is False and b["c2_selected"] is False and
            b["original_gap_maximum_continuations"] == GAP_UNRUN_CONTINUATION["maximum_continuations_for_this_source"] == 1,
            "BOOTSTRAP_RECOVERY_NOT_READY")
    require(b["recovery_claim_path"] ==
            "research/checkpoints/owner-native-verification/bootstrap-recoveries/53229931283.json" and
            b["source_order"] == [t["module"] for t in TARGETS],
            "BOOTSTRAP_RECOVERY_KEY_OR_SOURCES")
    raw_base = "https://raw.githubusercontent.com/" + REPOSITORY + "/"
    api = "https://api.github.com/repos/" + REPOSITORY
    def read_pinned(location):
        p = location["pin"]
        require(re.fullmatch(r"[0-9a-f]{40}", location["commit"]) and
                re.fullmatch(r"[A-Za-z0-9_./-]+", location["path"]) and ".." not in location["path"] and
                type(p["bytes"]) is int and 0 < p["bytes"] <= 2*CHUNK,
                "BOOTSTRAP_EVIDENCE_LOCATOR")
        raw = fetch_authority(raw_base + location["commit"] + "/" + location["path"], 2*CHUNK)
        require(len(raw) == p["bytes"] and sha_bytes(raw) == p["sha256"] and
                git_blob_sha1(raw) == p["git_blob"], "BOOTSTRAP_EVIDENCE_PIN")
        return raw, unique_json(raw)
    boot_raw, boot = read_pinned(b["bootstrap"])
    _, result = read_pinned(b["data_result"])
    _, index = read_pinned(b["member_index"])
    _, inputs = read_pinned(b["input_binding"])
    old_activation_raw, old_activation = read_pinned(b["original_activation"])
    selection = b["selection"]
    require(selection["run"] == b["original_run"] and selection["job"] == b["original_job"] and
            selection["head"] == b["original_head"] and selection["attempt"] == 1 and
            selection["artifact_id"] == 18437104814 and selection["archive_bytes"] == 1036499 and
            selection["archive_sha256"] == "9d3a694860cda479876eb0ee23fcfbb8062ddb5a4a296f001cfc4c8dcc5feb76" and
            selection["original_files"] == 6 and
            selection["activation_pin"] == b["original_activation"]["pin"],
            "BOOTSTRAP_ORIGINAL_SELECTION")
    original = unique_json(fetch_authority(api + "/actions/runs/" + str(b["original_run"]), 2*CHUNK))
    require(original["id"] == b["original_run"] and original["head_sha"] == b["original_head"] and
            original["run_attempt"] == 1 and original["status"] == "completed" and
            original["conclusion"] == "failure" and original["event"] == "push" and
            original["repository"]["full_name"] == REPOSITORY and
            original["repository"]["id"] == 1417407400,
            "BOOTSTRAP_ORIGINAL_RUN")
    require(result["status"] == "PASS_ORIGINAL_DATA_RECOVERY_NOT_NATIVE_ACCEPTANCE" and
            result["selection"] == index["selection"] == inputs["selection"] == selection and
            result["authority"]["mode"] == "DATA_ONLY" and
            result["authority"]["run_id"] == str(b["data_recovery_run"]) and
            result["authority"]["attempt"] == 1 and result["archive_api_requests"] == 1 and
            result["signed_delivery_requests"] in (0, 1) and
            all(result[k] == 0 for k in ("native_invocations", "provider_invocations",
                "source_claim_mutations", "repository_mutations", "original_job_log_requests")),
            "BOOTSTRAP_DATA_ZERO_EXECUTION")
    require(result["archive"]["bytes"] == selection["archive_bytes"] and
            result["archive"]["sha256"] == selection["archive_sha256"] and
            result["archive"]["original_files"] == 6 and
            result["original_archive_written"] is False and
            index["file_count"] == 6 and index["raw_archive_published"] is False and
            index["archive_contents_executed"] is False,
            "BOOTSTRAP_ARCHIVE_OR_MEMBERS")
    facts = result["facts"]
    bp = {"bytes": len(boot_raw), "sha256": sha_bytes(boot_raw), "git_blob": git_blob_sha1(boot_raw)}
    require(facts["status"] == "ORIGINAL_FAILED_BOOTSTRAP_ZERO_NATIVE" and
            facts["bootstrap_pin"] == bp and facts["bootstrap_actual_elapsed_ns"] is None and
            facts["original_native_receipt_present"] is False and facts["original_files"] == 6 and
            facts["completed_downloads"] == 5 and facts["refund"] is False and
            all(facts[k] == 0 for k in ("native_invocations", "provider_invocations", "source_admissions")),
            "BOOTSTRAP_FACTS_OR_COST")
    require(boot.get("status") == "FAILED_BOOTSTRAP_NO_NATIVE" and
            boot.get("native_started") is False and boot.get("error_type") == "HTTPError" and
            boot.get("error") == "HTTP Error 404: Not Found" and "elapsed_ns" not in boot and
            type(boot.get("started_monotonic_ns")) is int and boot["started_monotonic_ns"] > 0 and
            type(boot.get("started_unix_ns")) is int and type(boot.get("ended_unix_ns")) is int and
            boot["ended_unix_ns"] > boot["started_unix_ns"] > 0,
            "BOOTSTRAP_ORIGINAL_FAILURE")
    expected = inputs["original_input_files"]
    require(inputs["all_five_bodies_checked_whole"] is True and
            inputs["bootstrap"] == bp and len(expected) == 5 and
            all(inputs[k] == 0 for k in ("native_invocations", "provider_invocations", "source_admissions")),
            "BOOTSTRAP_FIVE_INPUTS")
    require([r["path"] for r in expected] == ["control/HOSTED_RUNNER.py", "control/ACTIVATION.json",
            "control/WORKFLOW.yml", "control/ACCEPTED_PROVIDER_IDENTITIES_201.json",
            "control/CLOSED_ACCEPTED_OBJECT_MANIFEST.json"] and
            expected[0]["pin"] == selection["runner_pin"] and
            expected[1]["pin"] == selection["activation_pin"] and
            expected[2]["pin"]["sha256"] == selection["workflow_sha256"] and
            [expected[3]["pin"]["bytes"], expected[3]["pin"]["sha256"]] == list(PHYSICAL_CUSTODY) and
            expected[3]["pin"]["git_blob"] == PHYSICAL_CUSTODY_GIT and
            [expected[4]["pin"]["bytes"], expected[4]["pin"]["sha256"]] == old_activation["closed_manifest_pin"],
            "BOOTSTRAP_INPUT_ORDER_OR_PINS")
    inventory = {r["path"]: r for r in index["files"]}
    require(len(index["files"]) == len(inventory) == 6 and
            set(inventory) == {r["path"] for r in expected} | {"control/BOOTSTRAP.json"} and
            all(inventory["control/BOOTSTRAP.json"][k] == bp[k] for k in bp),
            "BOOTSTRAP_MEMBER_INVENTORY")
    require(isinstance(boot.get("downloads"), list) and len(boot["downloads"]) == 5,
            "BOOTSTRAP_DOWNLOAD_COUNT")
    for row, downloaded in zip(expected, boot["downloads"]):
        require(all(inventory[row["path"]][k] == row["pin"][k] for k in ("bytes", "sha256", "git_blob")) and
                downloaded["url"] == raw_base + b["original_head"] + "/" + row["repository_path"] and
                downloaded["bytes"] == row["pin"]["bytes"] and
                downloaded["sha256"] == row["pin"]["sha256"],
                "BOOTSTRAP_DOWNLOAD_BINDING")
    require(old_activation["target_order"] == b["source_order"] and
            old_activation["approved_runner_sha256"] == selection["runner_pin"]["sha256"] and
            old_activation["approved_workflow_sha256"] == selection["workflow_sha256"] and
            old_activation["prior_attempt_accounting"] == PRIOR_ATTEMPT_ACCOUNTING and
            old_activation["gap_unrun_continuation"] == GAP_UNRUN_CONTINUATION and
            old_activation["limits"] == LIMITS and old_activation["runner_budget_seconds"] == 750 and
            old_activation["maximum_new_targets"] == 2,
            "BOOTSTRAP_ORIGINAL_ACTIVATION")
    records = b["bootstrap_consumed_records"]
    require(len(records) == 2 and old_activation["owner_authorization"]["claim_paths"] ==
            [r["path"] for r in records] and
            [r["path"] for r in records] == [
                "research/checkpoints/owner-native-verification/claims/" + TARGETS[0]["source_pin"][1] + ".json",
                GAP_UNRUN_CONTINUATION["continuation_claim_path"]] and
            b["preserved_consumed_record_count"] == len(PRIOR_ATTEMPT_ACCOUNTING["preserved_c2_records"] +
            PRIOR_ATTEMPT_ACCOUNTING["preserved_fresh_pair_records"] + records) == 6,
            "BOOTSTRAP_SIX_CONSUMED_RECORDS")
    for target, record in zip(TARGETS, records):
        require(record["commit"] == record["creation_head"] == b["original_head"],
                "BOOTSTRAP_CLAIM_CREATION_HEAD")
        raw, claim = read_pinned(record)
        current = fetch_authority(raw_base + prep + "/" + record["path"], 65536)
        current_head = fetch_authority(raw_base + head + "/" + record["path"], 65536)
        history = unique_json(fetch_authority(api + "/commits?sha=" + head +
                                             "&path=" + record["path"] + "&per_page=2", 2*CHUNK))
        require(raw == current == current_head and isinstance(history, list) and
                len(history) == 1 and history[0]["sha"] == b["original_head"],
                "BOOTSTRAP_CLAIM_HISTORY")
        require(claim["activation"] == {"bytes": len(old_activation_raw),
                "sha256": sha_bytes(old_activation_raw), "git_blob_sha1": git_blob_sha1(old_activation_raw)} and
                claim["schema"] == "p196-github-owner-consumed-source-attempt-v1" and
                claim["status"] == "CONSUMED_FOR_ONE_NATIVE_ATTEMPT" and
                claim["activation_id"] == old_activation["activation_id"] and
                claim["bootstrap_failure_refunds_attempt"] is False and
                claim["contract"]["module"] == target["module"] and
                claim["contract"]["source_pin"] == target["source_pin"] and
                claim["contract"]["source_git_sha1"] == target["source_git_sha1"] and
                claim["contract"]["audit_pin"] == target["audit_pin"] and
                claim["contract"]["audit_git_sha1"] == target["audit_git_sha1"] and
                claim["contract"]["target_order"] == b["source_order"] and
                claim["contract"]["gap_unrun_continuation"] == GAP_UNRUN_CONTINUATION,
                "BOOTSTRAP_CLAIM_CONTRACT")
    return {"status": "EXACT_ZERO_NATIVE_BOOTSTRAP_RECOVERY_EVIDENCE",
            "original_run": b["original_run"], "original_head": b["original_head"],
            "bootstrap": b["bootstrap"], "data_result": b["data_result"],
            "selection": selection, "preserved_consumed_records":
            PRIOR_ATTEMPT_ACCOUNTING["preserved_c2_records"] + PRIOR_ATTEMPT_ACCOUNTING["preserved_fresh_pair_records"] + records,
            "original_native_invocations": 0, "original_provider_invocations": 0,
            "original_actual_elapsed_ns": None, "unmeasured_reserve_ns": UNMEASURED_BOOTSTRAP_RESERVE_NS,
            "measured_prior_charge_ns": CARRIED_PRIOR_CHARGE_NS,
            "remaining_before_current_bootstrap_ns": b["remaining_before_current_bootstrap_ns"],
            "refund": False, "c2_selected": False, "new_gap_continuation": False}

def validate_bootstrap_input_routes(activation, script_path):
    base = script_path.parent
    bootstrap = unique_json((base / "BOOTSTRAP.json").read_bytes())
    require(bootstrap.get("status") == "BOOTSTRAP_EXACT_FILES_READY" and
            bootstrap.get("native_started") is False and
            type(bootstrap.get("elapsed_ns")) is int and bootstrap["elapsed_ns"] > 0,
            "Current bootstrap has not completed its exact prepared-file downloads")
    routes = [
        (PACKET+"/HOSTED_RUNNER.py", "HOSTED_RUNNER.py", activation["approved_runner_sha256"], None),
        (PACKET+"/activations/"+ACTIVATION_KEY+".json", "ACTIVATION.json", None, None),
        (".github/workflows/p196-owner-manager-first-pair-source-seven-compatible.yml",
         "WORKFLOW.yml", activation["approved_workflow_sha256"], None),
        (PACKET+"/ACCEPTED_PROVIDER_IDENTITIES_201.json", "ACCEPTED_PROVIDER_IDENTITIES_201.json",
         PHYSICAL_CUSTODY[1], PHYSICAL_CUSTODY[0]),
        (PACKET+"/CLOSED_ACCEPTED_OBJECT_MANIFEST.json", "CLOSED_ACCEPTED_OBJECT_MANIFEST.json",
         activation["closed_manifest_pin"][1], activation["closed_manifest_pin"][0]),
        (PACKET+"/CURRENT_CONTROL_REVIEW.json", "CURRENT_CONTROL_REVIEW.json",
         activation["current_control_review_pin"][1], activation["current_control_review_pin"][0]),
        (PACKET+"/IMPORTED_AUDIT_REVIEW.json", "IMPORTED_AUDIT_REVIEW.json",
         IMPORTED_AUDIT_REVIEW_PIN[1], IMPORTED_AUDIT_REVIEW_PIN[0])]
    require(isinstance(bootstrap.get("downloads"), list) and len(bootstrap["downloads"]) == len(routes),
            "Current bootstrap downloaded a different prepared-file set")
    result = []
    for (repository_path, filename, expected_sha, expected_bytes), row in zip(routes, bootstrap["downloads"]):
        path = base / filename
        require(path.is_file() and path.stat().st_size <= 2*CHUNK, "Missing bounded prepared bootstrap file")
        raw = path.read_bytes()
        require((expected_sha is None or sha_bytes(raw) == expected_sha) and
                (expected_bytes is None or len(raw) == expected_bytes) and
                row["url"] == "https://raw.githubusercontent.com/" + REPOSITORY + "/" +
                os.environ["GITHUB_SHA"] + "/" + repository_path and
                row["bytes"] == len(raw) and row["sha256"] == sha_bytes(raw),
                "Workflow download path, actual staged bytes or approved pin changed")
        result.append({"repository_path": repository_path, "staged_filename": filename,
                       "bytes": len(raw), "sha256": sha_bytes(raw), "git_blob": git_blob_sha1(raw)})
    return result

def validate_owner_authorization(activation, script_path):
    require("task" not in activation and "approved_task_id" not in activation,
            "Repository authority cannot accept a substituted Serotine task")
    require(os.environ.get("GITHUB_ACTOR") == "sodium-qed" and
            os.environ.get("GITHUB_ACTOR_ID") == "128518157" and
            os.environ.get("GITHUB_TRIGGERING_ACTOR") == "sodium-qed" and
            os.environ.get("GITHUB_REPOSITORY_ID") == "1417407400" and
            os.environ.get("GITHUB_WORKFLOW_SHA") == os.environ["GITHUB_SHA"] and
            os.environ.get("GITHUB_WORKFLOW_REF") == REPOSITORY +
            "/.github/workflows/p196-owner-manager-first-pair-source-seven-compatible.yml@refs/heads/main" and
            os.environ.get("GITHUB_JOB") == "verify" and
            os.environ.get("GITHUB_REF") == "refs/heads/main",
            "Wrong authenticated publishing account or workflow context")
    owner = activation["owner_authorization"]
    require(isinstance(owner, dict) and owner["kind"] ==
            "AUTHENTICATED_GITHUB_WRITER_ONE_ZERO_NATIVE_BOOTSTRAP_RECOVERY" and
            owner["writer"] == {"login": "sodium-qed", "id": 128518157},
            "Missing explicit repository publishing authority")
    now = int(time.time() * 1000)
    require(type(owner["issued_at_ms"]) is int and type(owner["expires_at_ms"]) is int and
            owner["issued_at_ms"] <= now + 60000 and
            750000 <= owner["expires_at_ms"] - owner["issued_at_ms"] <= 3600000 and
            now + 750000 < owner["expires_at_ms"],
            "Authorization is stale or cannot cover the bounded runner")
    claim_paths = [BOOTSTRAP_RECOVERY["recovery_claim_path"]]
    require(claim_paths == ["research/checkpoints/owner-native-verification/bootstrap-recoveries/53229931283.json"],
            "Wrong single-use original bootstrap recovery key")
    act_path = PACKET + "/activations/" + ACTIVATION_KEY + ".json"
    require(owner["claim_paths"] == claim_paths and "claim_pin" not in owner and
            len(set(claim_paths)) == 1,
            "Wrong joint bootstrap recovery key or circular binding")
    event_path = Path(os.environ["GITHUB_EVENT_PATH"])
    require(event_path.is_file() and event_path.stat().st_size <= 8 * CHUNK,
            "Missing bounded actual push event")
    event_raw = event_path.read_bytes()
    event = unique_json(event_raw)
    head = os.environ["GITHUB_SHA"]
    prep = activation["approved_preparation_commit"]
    require(event["ref"] == "refs/heads/main" and event["before"] == prep and
            event["after"] == head and event["forced"] is False and
            event["deleted"] is False and event["created"] is False,
            "Actual push does not extend the reviewed preparation")
    require(event["repository"]["full_name"] == REPOSITORY and
            event["repository"]["id"] == 1417407400 and
            event["sender"]["login"] == "sodium-qed" and event["sender"]["id"] == 128518157,
            "Actual push sender or repository mismatch")
    commits = event["commits"]
    require(len(commits) == 1 and commits[0]["id"] == head and
            event["head_commit"]["id"] == head, "Activation push must contain one exact commit")
    requests = []
    authority_deadline = time.monotonic() + 80
    def fetch_authority(url, maximum, absent=False):
        api_read = url.startswith("https://api.github.com/repos/" + REPOSITORY + "/")
        require(api_read or url.startswith("https://raw.githubusercontent.com/" + REPOSITORY + "/"),
                "Authority read escaped the fixed repository origins")
        headers = {"User-Agent": "p196-owner-native-verification",
                   "Accept": "application/vnd.github+json"}
        if api_read:
            token = os.environ.get("P196_AUTHORITY_TOKEN")
            require(isinstance(token, str) and bool(token),
                    "Read-only GitHub authority token is unavailable")
            headers["Authorization"] = "Bearer " + token
            headers["X-GitHub-Api-Version"] = "2022-11-28"
        class NoAuthorityRedirect(urllib.request.HTTPRedirectHandler):
            def redirect_request(self, request, response, code, message, response_headers, newurl):
                return None
        opener = urllib.request.build_opener(NoAuthorityRedirect())
        for attempt in range(3):
            remaining = authority_deadline - time.monotonic()
            require(remaining > 0 and int(time.time() * 1000) < owner["expires_at_ms"],
                    "Bounded authority-read deadline exceeded")
            request = urllib.request.Request(url, headers=headers, method="GET")
            try:
                with opener.open(request, timeout=min(20, remaining)) as response:
                    require(response.status == 200 and not response.headers.get("Link"),
                            "Unexpected or paginated authority response")
                    raw = response.read(maximum + 1)
                require(len(raw) <= maximum and time.monotonic() < authority_deadline,
                        "Authority response exceeds byte or time bound")
                requests.append({"url": url, "status": 200, "bytes": len(raw),
                                 "sha256": sha_bytes(raw), "attempt": attempt + 1,
                                 "authenticated_api_read": api_read})
                return raw
            except urllib.error.HTTPError as error:
                code = error.code
                if absent and code == 404:
                    error.close()
                    requests.append({"url": url, "status": 404, "required_absence": True,
                                     "attempt": attempt + 1})
                    return None
                retry_after = error.headers.get("Retry-After")
                remaining_header = error.headers.get("X-RateLimit-Remaining")
                reset_header = error.headers.get("X-RateLimit-Reset")
                rate_message = ""
                if code == 403 and retry_after is None and remaining_header != "0":
                    rate_message = error.read(4097)[:4096].decode("utf-8", errors="replace").lower()
                error.close()
                rate_limited = code == 429 or (code == 403 and
                    (retry_after is not None or remaining_header == "0" or
                     "rate limit" in rate_message or "secondary rate" in rate_message))
                requests.append({"url": url, "status": code, "attempt": attempt + 1,
                                 "authenticated_api_read": api_read,
                                 "rate_limited": rate_limited})
                require(rate_limited and attempt < 2,
                        "Authority HTTP read failed closed: " + str(code))
                delay = 0.0
                directed_wait = False
                if retry_after is not None:
                    value = retry_after.strip()
                    if re.fullmatch(r"[0-9]+", value):
                        delay = float(int(value))
                    else:
                        parsed = email.utils.parsedate_to_datetime(value)
                        require(parsed.tzinfo is not None, "Retry-After date lacks timezone")
                        delay = max(0.0, parsed.timestamp() - time.time())
                    directed_wait = True
                if remaining_header == "0":
                    require(isinstance(reset_header, str) and
                            re.fullmatch(r"[0-9]+", reset_header.strip()),
                            "Primary authority rate limit lacks an exact reset")
                    delay = max(delay, int(reset_header.strip()) - time.time())
                    directed_wait = True
                if not directed_wait:
                    delay = 60.0 * (2 ** attempt)
                delay = max(1.0, delay)
                remaining = authority_deadline - time.monotonic()
                require(delay + 1.0 < remaining and
                        int((time.time() + delay) * 1000) < owner["expires_at_ms"],
                        "Required authority rate-limit wait exceeds the original deadline")
                requests[-1]["wait_seconds"] = delay
                until = time.monotonic() + delay
                while time.monotonic() < until:
                    require(time.monotonic() < authority_deadline and
                            int(time.time() * 1000) < owner["expires_at_ms"],
                            "Authority expired during rate-limit wait")
                    time.sleep(min(1.0, max(0.0, until - time.monotonic())))
        raise VerificationError("Bounded authority retries exhausted")
    api = "https://api.github.com/repos/" + REPOSITORY
    commit_raw = fetch_authority(api + "/commits/" + head + "?per_page=100", CHUNK)
    commit = unique_json(commit_raw)
    require(commit["sha"] == head and len(commit["parents"]) == 1 and
            commit["parents"][0]["sha"] == prep, "Actual commit has the wrong preparation parent")
    files = commit["files"]
    require(len(files) == 2 and {row["filename"] for row in files} == {act_path, *claim_paths} and
            all(row["status"] == "added" and "previous_filename" not in row for row in files),
            "Commit API must show exactly activation and one joint bootstrap recovery claim")
    raw_base = "https://raw.githubusercontent.com/" + REPOSITORY + "/"
    activation_raw = (script_path.parent / "ACTIVATION.json").read_bytes()
    original_accounting, original_receipt, original_run, original_gap_claim = \
        validate_prior_attempt_accounting(activation, head, prep, fetch_authority)
    c = GAP_UNRUN_CONTINUATION
    original_activation_raw = fetch_authority(raw_base + c["original_activation"]["commit"] +
                                             "/" + c["original_activation"]["path"], 2*CHUNK)
    original_activation_pin = c["original_activation"]["pin"]
    require(len(original_activation_raw) == original_activation_pin["bytes"] and
            sha_bytes(original_activation_raw) == original_activation_pin["sha256"] and
            git_blob_sha1(original_activation_raw) == original_activation_pin["git_blob"],
            "Original Gap activation failed its complete immutable identity")
    require(c["original_public_receipt"] == PRIOR_ATTEMPT_ACCOUNTING["original_attempts"][2]["receipt"] and
            c["original_source_claim"] == PRIOR_ATTEMPT_ACCOUNTING["preserved_fresh_pair_records"][1],
            "Gap evidence does not use the exact third original receipt and consumed source claim")
    original_gap_evidence = validate_gap_unrun_evidence(activation, original_receipt,
        original_gap_claim, unique_json(original_activation_raw), original_run)
    bootstrap_evidence = validate_bootstrap_recovery(activation, head, prep, fetch_authority)
    bootstrap_routes = validate_bootstrap_input_routes(activation, script_path)
    claim_path = claim_paths[0]
    claim_raw = fetch_authority(raw_base + head + "/" + claim_path, 65536)
    require(fetch_authority(raw_base + prep + "/" + claim_path, 65536, absent=True) is None,
            "The one joint bootstrap recovery was already consumed at preparation")
    history = unique_json(fetch_authority(api + "/commits?sha=" + head +
                                         "&path=" + claim_path + "&per_page=2", 2*CHUNK))
    require(isinstance(history, list) and len(history) == 1 and history[0]["sha"] == head,
            "Bootstrap recovery history contains an earlier claim or deletion/recreation")
    claim = unique_json(claim_raw)
    contract = {
        "sources": [{"module": t["module"], "source_pin": t["source_pin"],
                     "source_git_sha1": t["source_git_sha1"], "audit_pin": t["audit_pin"],
                     "audit_git_sha1": t["audit_git_sha1"], "source_review_blob": t["source_review_blob"]}
                    for t in TARGETS],
        "target_order": activation["target_order"], "maximum_new_targets": 2,
        "imported_audit_review_pin": activation["imported_audit_review_pin"],
        "runner_sha256": activation["approved_runner_sha256"],
        "workflow_sha256": activation["approved_workflow_sha256"],
        "current_control_review_pin": activation["current_control_review_pin"],
        "closed_manifest_pin": activation["closed_manifest_pin"],
        "physical_custody_sha256": activation["physical_custody_sha256"],
        "standard_pins_sha256": activation["standard_pins_sha256"],
        "materializer_pin": MATERIALIZER_PIN, "materializer_input_pins": MATERIALIZER_INPUTS,
        "limits": activation["limits"], "runner_budget_seconds": 750,
        "required_leaf_actions": ["compile", "default_replay", "full_literal_audit"],
        "prior_attempt_accounting": PRIOR_ATTEMPT_ACCOUNTING,
        "original_gap_unrun_continuation": GAP_UNRUN_CONTINUATION,
        "bootstrap_recovery": BOOTSTRAP_RECOVERY,
        "unmeasured_bootstrap_reserve_ns": UNMEASURED_BOOTSTRAP_RESERVE_NS}
    require(claim["schema"] == "p196-github-owner-bootstrap-recovery-claim-v1" and
            claim["status"] == "CONSUMED_FOR_ONE_ZERO_NATIVE_BOOTSTRAP_RECOVERY" and
            claim["activation"] == {"bytes": len(activation_raw), "sha256": sha_bytes(activation_raw),
                                    "git_blob_sha1": git_blob_sha1(activation_raw)} and
            claim["activation_id"] == activation["activation_id"] and
            claim["preparation_commit"] == prep and claim["writer"] == owner["writer"] and
            claim["issued_at_ms"] == owner["issued_at_ms"] and
            claim["expires_at_ms"] == owner["expires_at_ms"] and claim["contract"] == contract,
            "Fresh joint claim does not bind this exact separately reviewed bootstrap recovery")
    require(claim["serotine_identity_or_fence_claimed"] is False and
            claim["existing_serotine_workflows_modified"] is False and
            claim["automatic_retry"] is False and claim["refund"] is False and
            claim["original_source_claims_reused"] is False and
            claim["original_gap_continuation_reused"] is False,
            "Recovery cannot reuse old claims, impersonate another authority or refund an attempt")
    verified_claims = [{"path": claim_path, "claim": claim, "bytes": len(claim_raw),
                        "sha256": sha_bytes(claim_raw)}]
    require(activation["legacy_preflight"]["same_source_active_runs"] == [] and
            activation["legacy_preflight"]["same_source_admission_observed"] is False and
            activation["legacy_preflight"]["manager_consumed_dispatch_reused"] is False and
            activation["legacy_preflight"]["original_source_seven_dispatch_reused"] is False and
            activation["legacy_preflight"]["current_manager_coordination"],
            "Missing explicit current nonduplicate intake qualification")
    exact_write(script_path.parent / "OWNER_AUTHORITY.json",
                (json.dumps({"status": "PASS_ACTUAL_OWNER_PUSH_ONE_ZERO_NATIVE_BOOTSTRAP_RECOVERY",
                             "original_accounting": original_accounting,
                             "original_gap_evidence": original_gap_evidence,
                             "bootstrap_recovery": bootstrap_evidence,
                             "bootstrap_input_routes": bootstrap_routes,
                             "actual_head": head, "preparation": prep,
                             "event_bytes": len(event_raw), "event_sha256": sha_bytes(event_raw),
                             "claims": verified_claims, "requests": requests,
                             "checked_unix_ns": time.time_ns()}, indent=2) + "\n").encode())

def validate_activation(activation, script_path):
    require(activation["enabled"] is True and activation["status"] ==
            "OWNER_APPROVED_MANAGER_FIRST_PAIR_SOURCE_SEVEN_COMPATIBLE_THREE_GATES", "Activation is disabled")
    require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY, "Wrong repository")
    require(os.environ.get("GITHUB_REF_NAME") == BRANCH == activation["expected_branch"],
            "Wrong existing custody branch")
    require(os.environ.get("GITHUB_EVENT_NAME") == "push", "Only the reviewed push route is allowed")
    require(os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "Automatic reruns are not authorized")
    require(re.fullmatch(r"[0-9a-f]{40}", os.environ["GITHUB_SHA"]), "No actual commit identity")
    require(re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_.-]{7,100}", activation["activation_id"]),
            "Invalid unique activation identifier")
    require(re.fullmatch(r"[0-9a-f]{40}", activation["approved_preparation_commit"]),
            "Missing already-existing reviewed preparation commit")
    require(activation["approved_runner_sha256"] == fingerprint(script_path)["sha256"],
            "Current runner is not the approved runner")
    require(activation["target_order"] == [row["module"] for row in TARGETS] and
            activation["maximum_new_targets"] == 2, "Broadened native scope")
    require(activation["physical_custody_sha256"] == PHYSICAL_CUSTODY[1] and
            activation["standard_pins_sha256"] == STANDARD_PINS[1],
            "Wrong accepted-provider or runtime pins")
    require(activation["limits"] == LIMITS and activation["runner_budget_seconds"] == 750,
            "Resource envelope differs from approved proposal")
    require(activation["provider_restoration"] == {
        "mode": "EXACT_ACCEPTED_OBJECT_BYTES_ONLY", "accepted_modules": 201,
        "provider_compile_count": 0, "provider_replay_count": 0,
        "new_provider_mathematical_credit": 0}, "Provider rebuilding or replay was requested")
    for key in ("closed_manifest_pin", "current_control_review_pin", "imported_audit_review_pin"):
        pin = activation[key]
        require(isinstance(pin, list) and len(pin) == 2 and
                isinstance(pin[0], int) and not isinstance(pin[0], bool) and 0 < pin[0] <= 2 * CHUNK and
                isinstance(pin[1], str) and re.fullmatch(r"[0-9a-f]{64}", pin[1]),
                "Missing complete current closure or control-review binding")
    require(tuple(activation["imported_audit_review_pin"]) == IMPORTED_AUDIT_REVIEW_PIN,
            "Focused imported audit review differs")
    require(PRIOR_ATTEMPT_ACCOUNTING["ready"] is True and
            activation.get("prior_attempt_accounting") == PRIOR_ATTEMPT_ACCOUNTING and
            activation.get("gap_unrun_continuation") == GAP_UNRUN_CONTINUATION,
            "All three exact whole charges and original Gap UNRUN evidence must be bound")
    require(BOOTSTRAP_RECOVERY["ready"] is True and
            activation.get("bootstrap_recovery") == BOOTSTRAP_RECOVERY and
            activation.get("unmeasured_bootstrap_reserve_ns") == UNMEASURED_BOOTSTRAP_RESERVE_NS,
            "Missing separately reviewed zero-native bootstrap recovery")
    validate_owner_authorization(activation, script_path)
    dedup = activation["deduplication"]
    require(dedup["selected_target_scope_checked"] is True and
            dedup["no_other_selected_target_launch_active"] is True and
            dedup["no_observed_selected_target_acceptance"] is True and
            dedup["old70705_unknown_not_reinterpreted"] is True,
            "Current native ownership or interrupted history has not been preserved")
    prior = activation["prior_accounting"]
    require(isinstance(prior, dict) and prior["prior_consumed_seconds"] is None and
            prior["all_column50_seconds"] is None and
            prior["old70705_status"] == "INTERRUPTED_UNKNOWN" and
            prior["unknown_historical_remainder"] == "UNQUANTIFIED",
            "Historical unknown cost was replaced by an exact total")
    known = prior["all_column50_known_lower_bound_seconds"]
    require(isinstance(known, str) and re.fullmatch(r"[0-9]+(?:\.[0-9]+)?", known) and
            Decimal(known).is_finite(), "Missing current known lower bound")
    require(isinstance(prior.get("historical_evidence"), list) and prior["historical_evidence"],
            "Missing retained historical receipt locators")

def emit_leaf_failure_excerpt(report, evidence):
    """Best-effort Actions visibility only; original full logs remain mandatory."""
    try:
        statuses = {"FAILED_ACTUAL_STAGE", "FAILED_QUERY_VALIDATION",
                    "FAILED_SUBPROCESS_EXCEPTION"}
        for row in report.get("stages", []):
            label, status = row.get("label"), row.get("status")
            if row.get("role") != "leaf" or status not in statuses:
                continue
            if not isinstance(label, str) or not re.fullmatch(r"[A-Za-z0-9_.-]{1,200}", label):
                continue
            code = row.get("returncode")
            if not isinstance(code, int) or isinstance(code, bool):
                code = None
            ns = row.get("stage_elapsed_ns")
            if not isinstance(ns, int) or isinstance(ns, bool) or ns < 0:
                ns = None
            charge = row.get("stage_elapsed_seconds")
            if not isinstance(charge, str) or not re.fullmatch(r"[0-9]+(?:\.[0-9]+)?", charge):
                charge = None
            log = evidence / "logs" / (label + ".log")
            try:
                with log.open("rb") as stream:
                    raw = stream.read(16 * 1024)
                text = raw.decode("utf-8", errors="replace")
            except OSError:
                raw, text = b"", "[LEAF_LOG_UNAVAILABLE]"
            safe_lines = []
            for line in text.splitlines():
                if re.search(r"(?i)(authorization|bearer|BEGIN .*PRIVATE KEY|"
                             r"(?:password|passwd|credentials?|secret|token|cookie|"
                             r"access[_ -]?key|private[_ -]?key)\s*[:=]|"
                             r"gh[pousr]_[A-Za-z0-9]|github_pat_|AKIA[0-9A-Z]{16})", line):
                    safe_lines.append("[REDACTED_SENSITIVE_LINE]")
                else:
                    safe_lines.append(re.sub(r"(?i)[a-z][a-z0-9+.-]*://\S+",
                                             "[REDACTED_URL]", line))
            safe_text = "\n".join(safe_lines)
            total = row.get("log", {}).get("bytes")
            if not isinstance(total, int) or isinstance(total, bool) or total < 0:
                total = None
            summary = {"status": status, "label": label, "returncode": code,
                       "charge_scope": "closed_leaf_stage",
                       "stage_elapsed_ns": ns, "stage_elapsed_seconds": charge,
                       "source_log_bytes_read": len(raw), "source_log_bytes_total": total}
            def rendered(count):
                item = {**summary, "log_excerpt": safe_text[:count],
                        "excerpt_truncated": count < len(safe_text) or
                        (total is not None and total > len(raw))}
                return "P196_LEAF_FAILURE " + json.dumps(
                    item, ensure_ascii=True, sort_keys=True).replace("::", "\\u003a\\u003a")
            low, high = 0, len(safe_text)
            while low < high:
                middle = (low + high + 1) // 2
                if len(rendered(middle).encode("ascii")) + 1 <= 16 * 1024:
                    low = middle
                else:
                    high = middle - 1
            message = rendered(low)
            if len(message.encode("ascii")) + 1 <= 16 * 1024:
                print(message, flush=True)
            return
    except Exception:
        # Visibility cannot change gate results, cleanup, original logs or admission.
        return

def emit_public_admitted_evidence(evidence, targets, provider_modules):
    """Read-only, optional transport after finalization; no gate or receipt edits."""
    import base64 as b64
    import hashlib as hh
    import json as jj
    import os as oo
    import re as rr
    import select as ss
    import stat as st
    import time as tt
    from urllib.parse import parse_qsl, urlsplit, urlunsplit

    PREFIX = b"P196_PUBLIC_EVIDENCE_V1 "
    MAX_BUNDLE, MAX_RECORD, RAW_CHUNK = 16 * 1024 * 1024, 600000, 32768
    deadline = tt.monotonic() + 10.0
    root_fd = output_fd = old_blocking = bundle_id = None
    secret_pattern = rr.compile(
        rb"(?i)(?:-----BEGIN [A-Z ]*PRIVATE KEY-----|github_pat_[A-Za-z0-9_]{12,}|"
        rb"gh[pousr]_[A-Za-z0-9]{20,}|AKIA[0-9A-Z]{16}|"
        rb"(?:authorization|proxy-authorization)\s*[:=]\s*(?:bearer|basic)\s+\S+|"
        rb"(?:password|passwd|client_secret|access_token|private_key)"
        rb"\s*[:=]\s*[\"']?[A-Za-z0-9_+/=-]{8,})")
    secret_keys = {"authorization", "proxy-authorization", "password", "passwd",
                   "secret", "token", "cookie", "access_token", "client_secret",
                   "private_key", "credentials"}

    def need(ok):
        if not ok:
            raise ValueError("PUBLIC_EXPORT_REJECTED")

    def remaining():
        seconds_left = deadline - tt.monotonic()
        need(seconds_left > 0)
        return seconds_left

    def pin(raw, mode=None):
        value = {"bytes": len(raw), "sha256": hh.sha256(raw).hexdigest(),
                 "git_blob_sha1": hh.sha1(
                     b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()}
        if mode is not None:
            value["permissions"] = mode
        return value

    def unique(pairs):
        result = {}
        for key, value in pairs:
            need(key not in result)
            result[key] = value
        return result

    def line(value):
        raw = PREFIX + jj.dumps(value, ensure_ascii=True, sort_keys=True,
                                separators=(",", ":")).encode("ascii") + b"\n"
        need(len(raw) <= MAX_RECORD)
        return raw

    def open_root():
        path = oo.fspath(evidence)
        need(isinstance(path, str) and path.startswith("/") and len(path) <= 4096)
        parts = path.split("/")
        need(all(part not in (".", "..") for part in parts))
        flags = oo.O_RDONLY | oo.O_DIRECTORY | oo.O_NOFOLLOW | oo.O_CLOEXEC
        fd = oo.open("/", flags)
        try:
            for part in parts:
                if part:
                    nxt = oo.open(part, flags, dir_fd=fd)
                    oo.close(fd)
                    fd = nxt
            return fd
        except BaseException:
            oo.close(fd)
            raise

    def read_fixed(parts):
        need(parts and all(isinstance(p, str) and p not in ("", ".", "..") and
                           "/" not in p and "\0" not in p for p in parts))
        fd = oo.dup(root_fd)
        try:
            for part in parts[:-1]:
                nxt = oo.open(part, oo.O_RDONLY | oo.O_DIRECTORY |
                              oo.O_NOFOLLOW | oo.O_CLOEXEC, dir_fd=fd)
                oo.close(fd)
                fd = nxt
            leaf = oo.open(parts[-1], oo.O_RDONLY | oo.O_NOFOLLOW |
                           oo.O_CLOEXEC | oo.O_NONBLOCK, dir_fd=fd)
            try:
                before = oo.fstat(leaf)
                need(st.S_ISREG(before.st_mode) and 0 <= before.st_size <= MAX_BUNDLE)
                chunks, size = [], 0
                while True:
                    remaining()
                    chunk = oo.read(leaf, min(1024 * 1024, MAX_BUNDLE + 1 - size))
                    if not chunk:
                        break
                    chunks.append(chunk)
                    size += len(chunk)
                    need(size <= MAX_BUNDLE)
                after = oo.fstat(leaf)
                fields = ("st_dev", "st_ino", "st_size", "st_mtime_ns", "st_mode")
                need(all(getattr(before, k) == getattr(after, k) for k in fields)
                     and size == before.st_size)
                return b"".join(chunks), st.S_IMODE(before.st_mode)
            finally:
                oo.close(leaf)
        finally:
            oo.close(fd)

    def is_signed(value):
        need(len(value) <= 32768)
        parsed = urlsplit(value)
        if parsed.scheme.lower() not in ("http", "https"):
            return False
        need(parsed.username is None and parsed.password is None)
        keys = [key.casefold() for key, _ in parse_qsl(parsed.query, keep_blank_values=True)]
        keys += [key.casefold() for key, _ in parse_qsl(parsed.fragment, keep_blank_values=True)]
        return any(key in {"sig", "signature", "token", "access_token", "jwt"} or
                   key.startswith(("x-amz-", "x-goog-")) for key in keys)

    def reject_credentials(raw):
        need(secret_pattern.search(raw) is None)
        for match in rr.finditer(rb"https?://[^\s\"'<>\\\x00-\x20]+", raw):
            need(not is_signed(match.group().decode("ascii", errors="strict")))

    def sanitize_receipt(original):
        text = original.decode("utf-8", errors="strict")
        receipt = jj.loads(text, object_pairs_hook=unique)
        replacements, changes = [], []
        for token in rr.finditer(r'"(?:[^"\\]|\\.)*"', text):
            value = jj.loads(token.group())
            if value.startswith(("http://", "https://")) and is_signed(value):
                parsed = urlsplit(value)
                public = urlunsplit((parsed.scheme, parsed.netloc, parsed.path, "", ""))
                changes.append({
                    "original_url_sha256": hh.sha256(value.encode("utf-8")).hexdigest(),
                    "original_url_bytes": len(value.encode("utf-8")),
                    "public_url": public,
                    "public_url_sha256": hh.sha256(public.encode("utf-8")).hexdigest(),
                    "removed_components": [key for key, present in
                                           (("query", parsed.query), ("fragment", parsed.fragment))
                                           if present],
                    "original_json_character_span": [token.start(), token.end()]})
                replacements.append((token.start(), token.end(), jj.dumps(public, ensure_ascii=True)))
        public_text = text
        for start, end, replacement in reversed(replacements):
            public_text = public_text[:start] + replacement + public_text[end:]
        raw = public_text.encode("utf-8")
        stack = [jj.loads(public_text, object_pairs_hook=unique)]
        while stack:
            value = stack.pop()
            if isinstance(value, dict):
                for key, item in value.items():
                    if key.casefold() in secret_keys:
                        need(item in (None, False, "", "[REDACTED]"))
                    stack.append(item)
            elif isinstance(value, list):
                stack.extend(value)
            elif isinstance(value, str):
                reject_credentials(value.encode("utf-8"))
        reject_credentials(raw)
        return receipt, raw, changes

    def check_pin(raw, mode, expected):
        actual = pin(raw, mode)
        need(all(actual[key] == expected[key] for key in ("bytes", "sha256", "permissions")))
        return actual

    def write_all(raw):
        view = memoryview(raw)
        while view:
            _, ready, _ = ss.select([], [output_fd], [], remaining())
            need(bool(ready))
            try:
                count = oo.write(output_fd, view)
            except BlockingIOError:
                continue
            need(count > 0)
            view = view[count:]

    try:
        need(isinstance(targets, list) and 1 <= len(targets) <= 8)
        names = [spec["module"] for spec in targets]
        need(len(set(names)) == len(names) and all(
            isinstance(name, str) and len(name) <= 200 and
            rr.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*", name)
            for name in names))
        need(not (set(names) & set(provider_modules)))
        root_fd = open_root()
        original, receipt_mode = read_fixed(("LEAN_VERIFICATION.json",))
        receipt, public, redactions = sanitize_receipt(original)
        need(receipt["target_order"] == names and
             receipt["final_input_integrity_errors"] == [] and
             receipt["runtime_inputs_unchanged"] is True and
             type(receipt["terminal_observed_unix_ns"]) is int and
             receipt["terminal_observed_unix_ns"] > 0 and
             receipt["provider_reconstruction_attempts"] == 0 and
             receipt["accepted_provider_stage_reruns_started"] == 0 and
             receipt["accepted_provider_replays_started"] == 0 and
             receipt["accepted_source_recompilations_started"] == 0 and
             receipt["provider_verification_is_repeated"] is False)
        admitted = receipt["accepted_modules"]
        need(isinstance(admitted, list) and
             admitted == receipt["component_verified_prefix"] and
             admitted == names[:len(admitted)])
        # This DATA-only successor also transports the finalized receipt when no target was admitted.
        components = receipt["modules"]
        need([row["module"] for row in components] == names)
        files = [{"path": "public/LEAN_VERIFICATION.redacted.json",
                  "role": "complete_public_receipt", "module": None,
                  "data": public, "identity": pin(public, receipt_mode)}]
        total_raw = len(public)
        for index, spec in enumerate(targets):
            module = spec["module"]
            if module not in admitted:
                continue
            component = components[index]
            need(component["accepted"] is True and
                 component["status"] == "PASS_COMPILE_DEFAULT_REPLAY_FULL_LITERAL_AUDIT" and
                 component["source_query_count"] == len(spec["source_queries"]) and
                 component["full_audit_query_count"] == len(spec["audit_queries"]) and
                 component["source_query_outputs"] == len(spec["source_queries"]) and
                 component["audit_query_outputs"] == len(spec["audit_queries"]) and
                 component["full_literal_declarations"] == spec["literal_declarations"])
            base = str(index + 1).zfill(2) + "_" + module
            for suffix, kind, query_status in (
                ("compile", "compile", "PASS_ALL_ORDERED_QUERIES"),
                ("default_same_object_replay", "default_replay", "NOT_EVALUATED"),
                ("full_literal_audit", "full_literal_audit", "PASS_ALL_ORDERED_QUERIES")
            ):
                label = base + "_" + suffix
                stages = [row for row in receipt["stages"] if row["label"] == label]
                need(len(stages) == 1)
                stage = stages[0]
                need(stage["role"] == "leaf" and stage["kind"] == kind and
                     stage["status"] == "PASS" and type(stage["returncode"]) is int and
                     stage["returncode"] == 0 and stage["query_status"] == query_status and
                     stage["timed_out"] is False and stage["measured_cpu_overrun"] is False and
                     stage["measured_wall_overrun"] is False and
                     stage["output_limit_exceeded"] is False and
                     stage["protected_unchanged"] is True)
                path = "logs/" + label + ".log"
                need(stage["log"]["path"] == path)
                raw, mode = read_fixed(("logs", label + ".log"))
                got = check_pin(raw, mode, stage["log"])
                reject_credentials(raw)
                files.append({"path": path, "role": kind + "_log", "module": module,
                              "data": raw, "identity": got})
                total_raw += len(raw)
                need(total_raw <= MAX_BUNDLE)
            parts = module.split(".")
            path = "objects/" + "/".join(parts) + ".olean"
            objects = [row for row in receipt["generated_objects_preserved"]
                       if row["module"] == module]
            need(len(objects) == 1 and objects[0]["component_accepted"] is True and
                 objects[0]["path"] == path)
            raw, mode = read_fixed(tuple(["objects"] + parts[:-1] + [parts[-1] + ".olean"]))
            got = check_pin(raw, mode, objects[0])
            check_pin(raw, mode, component["compiled_object"])
            reject_credentials(raw)
            files.append({"path": path, "role": "admitted_leaf_object", "module": module,
                          "data": raw, "identity": got})
            total_raw += len(raw)
            need(total_raw <= MAX_BUNDLE)
        inventory = []
        for index, item in enumerate(files):
            count = max(1, (len(item["data"]) + RAW_CHUNK - 1) // RAW_CHUNK)
            inventory.append({"file_index": index, "path": item["path"],
                              "role": item["role"], "module": item["module"],
                              "chunk_count": count, **item["identity"]})
        manifest = {
            "schema": "p196-public-admitted-evidence-v1",
            "admitted_modules": admitted, "target_order": names,
            "original_receipt": pin(original, receipt_mode),
            "public_receipt": pin(public, receipt_mode),
            "receipt_redactions": redactions, "files": inventory,
            "file_count": len(files), "total_raw_bytes": total_raw,
            "total_chunks": sum(row["chunk_count"] for row in inventory),
            "maximum_wire_bundle_bytes": MAX_BUNDLE,
            "maximum_record_bytes": MAX_RECORD, "raw_chunk_bytes": RAW_CHUNK,
            "charge_scope": "Optional post-finalization transport; original receipt and charge scope unchanged.",
            "provider_file_exports": 0}
        manifest_raw = jj.dumps(manifest, ensure_ascii=True, sort_keys=True,
                                separators=(",", ":")).encode("ascii")
        bundle_id = hh.sha256(manifest_raw).hexdigest()
        lines = [line({"event": "BEGIN", "bundle_id": bundle_id, "manifest": manifest})]
        for index, item in enumerate(files):
            raw = item["data"]
            for chunk_index in range(inventory[index]["chunk_count"]):
                chunk = raw[chunk_index * RAW_CHUNK:(chunk_index + 1) * RAW_CHUNK]
                lines.append(line({
                    "event": "CHUNK", "bundle_id": bundle_id, "file_index": index,
                    "chunk_index": chunk_index, "chunk_count": inventory[index]["chunk_count"],
                    "file_bytes": len(raw), "file_sha256": item["identity"]["sha256"],
                    "file_git_blob_sha1": item["identity"]["git_blob_sha1"],
                    "raw_bytes": len(chunk), "raw_sha256": hh.sha256(chunk).hexdigest(),
                    "base64": b64.b64encode(chunk).decode("ascii")}))
        wire_before_end = sum(map(len, lines))
        stream_hash = hh.sha256()
        for record in lines:
            stream_hash.update(record)
        lines.append(line({
            "event": "END", "bundle_id": bundle_id, "manifest_sha256": bundle_id,
            "files": len(files), "chunks": manifest["total_chunks"],
            "wire_bytes_before_end": wire_before_end,
            "stream_sha256_before_end": stream_hash.hexdigest()}))
        need(sum(map(len, lines)) <= MAX_BUNDLE)
        remaining()
        output_fd = oo.dup(1)
        old_blocking = oo.get_blocking(output_fd)
        oo.set_blocking(output_fd, False)
        for record in lines:
            write_all(record)
    except Exception as error:
        # Preserve the runner's existing external cancellation signal semantics.
        if type(error).__name__ == "StoppedBySignal":
            raise
        # No exception text, private URL, receipt fragment or source bytes are printed.
        try:
            if output_fd is None:
                output_fd = oo.dup(1)
                old_blocking = oo.get_blocking(output_fd)
                oo.set_blocking(output_fd, False)
            write_all(line({"event": "FAILED", "bundle_id": bundle_id,
                            "reason": "OPTIONAL_EXPORT_NOT_COMPLETED"}))
        except Exception as fallback_error:
            if type(fallback_error).__name__ == "StoppedBySignal":
                raise
    finally:
        if output_fd is not None:
            try:
                try:
                    if old_blocking is not None:
                        oo.set_blocking(output_fd, old_blocking)
                finally:
                    oo.close(output_fd)
            except OSError:
                pass
        if root_fd is not None:
            try:
                oo.close(root_fd)
            except OSError:
                pass

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--root", type=Path, required=True)
    args = parser.parse_args()
    root = args.root.resolve(strict=True)
    evidence = root / "evidence"
    run = None
    try:
        activation_raw = (evidence / "control/ACTIVATION.json").read_bytes()
        bootstrap_raw = (evidence / "control/BOOTSTRAP.json").read_bytes()
        activation, bootstrap = unique_json(activation_raw), unique_json(bootstrap_raw)
        validate_activation(activation, Path(__file__).resolve())
        closure_raw = (evidence / "control/CLOSED_ACCEPTED_OBJECT_MANIFEST.json").read_bytes()
        custody_raw = (evidence / "control/ACCEPTED_PROVIDER_IDENTITIES_201.json").read_bytes()
        review_raw = (evidence / "control/CURRENT_CONTROL_REVIEW.json").read_bytes()
        bind_raw(closure_raw, tuple(activation["closed_manifest_pin"]), "Closed accepted-object manifest")
        bind_raw(custody_raw, PHYSICAL_CUSTODY, "Exact201 original provider source/object/admission identities")
        require(git_blob_sha1(custody_raw) == PHYSICAL_CUSTODY_GIT, "Physical custody Git pin changed")
        bind_raw(review_raw, tuple(activation["current_control_review_pin"]), "Current genuine control review")
        audit_review_raw = (evidence / "control/IMPORTED_AUDIT_REVIEW.json").read_bytes()
        bind_raw(audit_review_raw, IMPORTED_AUDIT_REVIEW_PIN, "Sole focused imported-audit review")
        require(git_blob_sha1(audit_review_raw) == IMPORTED_AUDIT_REVIEW_GIT,
                "Focused imported-audit review Git changed")
        closure, custody = unique_json(closure_raw), unique_json(custody_raw)
        validate_closed_manifest(closure, custody)
        exact_write(evidence / "control/ACTIVATION_CONSUMED.json",
                    (json.dumps({"activation_id": activation["activation_id"],
                                 "actual_commit": os.environ["GITHUB_SHA"],
                                 "run_id": os.environ["GITHUB_RUN_ID"],
                                 "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
                                 "consumed_unix_ns": time.time_ns(),
                                 "activation_sha256": sha_bytes(activation_raw)},
                                indent=2) + "\n").encode())
        run = Run(root, activation, bootstrap, closure, custody)
        def interrupted(signum, _frame):
            if run.active_pid is not None:
                run.stop_group(run.active_pid, signal.SIGKILL)
            raise StoppedBySignal("Parent received signal " + str(signum))
        signal.signal(signal.SIGTERM, interrupted)
        signal.signal(signal.SIGINT, interrupted)
        run.execute()
    except BaseException as error:
        failure = {"status": "FAILED_ATTEMPT_PREFIX_REQUIRES_FINAL_BINDINGS",
                   "error_type": type(error).__name__, "error": str(error),
                   "traceback": traceback.format_exc(), "observed_unix_ns": time.time_ns()}
        atomic_json(evidence / "FAILURE.json", failure)
        if run is not None:
            run.report["failure"] = failure
            run.save()
        else:
            failure["status"] = "FAILED_PREACTIVATION_NO_NATIVE"
            atomic_json(evidence / "PREACTIVATION_FAILURE.json", failure)
        raise
    finally:
        if run is not None:
            emit_leaf_failure_excerpt(run.report, evidence)
            complete = run.finalize()
            try:
                emit_public_admitted_evidence(
                    evidence, TARGETS,
                    [row["module"] for row in run.closure["objects"]])
            except Exception as export_error:
                if type(export_error).__name__ == "StoppedBySignal":
                    raise
            if not complete and "failure" not in run.report:
                raise VerificationError("Final input binding rejected complete component admission")

if __name__ == "__main__":
    main()
