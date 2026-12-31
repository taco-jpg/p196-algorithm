#!/usr/bin/env python3
"""Disabled fourteen-return first-high boundary: one new source with241 exact accepted providers. Native authority remains unset."""
import argparse
import base64
import gzip
import zlib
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
PACKET = "research/checkpoints/first-hit-fourteen-return-boundary-owner-verification"
PHYSICAL_CUSTODY = (482488, "5ff50b252e4fe6fbbd1c25b24285f35f636a66b22bd4d3df265812fd5d57c6f3")
PHYSICAL_CUSTODY_GIT = "e97913833c87948a3cd55439f8d882e7f9cc9adf"
SELECTED_PROVIDERS = ["P196.Foundations.LychrelDigitSums","P196.Agent104P620Witness.PrefixInverse","P196.Agent104P620Witness.ActualPrefix","P196.Agent104P620Witness.PrefixCertificate","P196.Agent104P620Witness.LongRowsBase","P196.Agent104P620Witness.FastInverse","P196.Agent104P620Witness.FastRowsBase","P196.Agent104P620Witness.PalindromeBridge","P196.Agent104P620Witness.ShortBoundary","P196.Agent104P620Witness.Agent124PrefixK","P196.Agent117P2641.Agent124PrefixR","P196.Agent117P2641.Agent124LeadOne","P196.Agent117P2641.Agent124PrefixL","P196.Agent117P2641.Agent124FastPred","P196.Agent117P2641.Agent124CodeCert","P196.Agent124ForwardInvariant.Agent124Forward","P196.Direct196Overflow.Finite110","P196.Direct196Overflow.ZeroGapA","P196.Direct196Overflow.ZeroGapB","P196.Direct196Overflow.ZeroGapBActual","P196.Direct196Overflow.ZeroGapAActual","P196.Direct196Overflow.ZeroGapBWhole","P196.Direct196Overflow.ZeroGapAWhole","P196.Direct196Overflow.ZeroGapAImageWidth","P196.Agent124ForwardInvariant.A124W3Data000","P196.Agent124ForwardInvariant.A124W3Data001","P196.Agent124ForwardInvariant.A124W3Tree","P196.Agent124ForwardInvariant.A124W3Fwd000","P196.Agent124ForwardInvariant.A124W3Fwd001","P196.Agent124ForwardInvariant.A124W3Fwd002","P196.Agent124ForwardInvariant.A124W3Fwd003","P196.Agent124ForwardInvariant.A124W3Branch","P196.Agent124ForwardInvariant.A124W3Final","P196.Direct196Overflow.ForwardPrefix","P196.Direct196Overflow.Prefix11011","P196.Direct196Overflow.Prefix1011Fifth","P196.Direct196Overflow.Boundary","P196.Direct196Overflow.Prefix10101SixthData","P196.Direct196Overflow.Prefix10101SixthRows0","P196.Direct196Overflow.Prefix10101SixthRows1","P196.Direct196Overflow.Prefix10101SixthRows2","P196.Direct196Overflow.Prefix10101SixthRows3","P196.Direct196Overflow.Prefix10101SixthShort","P196.Direct196Overflow.Prefix10101Sixth","P196.Direct196Overflow.Prefix1100Sixth","P196.Direct196Overflow.DigitBoundary","P196.Direct196Overflow.SixthBoundary","P196.Direct196Overflow.Prefix101001SeventhData","P196.Direct196Overflow.Prefix101001SeventhRows0","P196.Direct196Overflow.Prefix101001SeventhRows1","P196.Direct196Overflow.Prefix101001SeventhRows2","P196.Direct196Overflow.Prefix101001SeventhRows3","P196.Direct196Overflow.Prefix101001SeventhRows4","P196.Direct196Overflow.Prefix101001SeventhRows5","P196.Direct196Overflow.Prefix101001SeventhRows6","P196.Direct196Overflow.Prefix101001SeventhRows7","P196.Direct196Overflow.Prefix101001SeventhRows8","P196.Direct196Overflow.Prefix101001SeventhRows9","P196.Direct196Overflow.Prefix101001SeventhRows10","P196.Direct196Overflow.Prefix101001SeventhRows11","P196.Direct196Overflow.Prefix101001SeventhRows12","P196.Direct196Overflow.Prefix101001SeventhRows13","P196.Direct196Overflow.Prefix101001SeventhRows14","P196.Direct196Overflow.Prefix101001SeventhRows15","P196.Direct196Overflow.Prefix101001SeventhShortBase","P196.Direct196Overflow.Prefix101001SeventhShortSlices0","P196.Direct196Overflow.Prefix101001SeventhShortSlices1","P196.Direct196Overflow.Prefix101001SeventhShortSlices2","P196.Direct196Overflow.Prefix101001SeventhShortSlices3","P196.Direct196Overflow.Prefix101001SeventhShortSlices4","P196.Direct196Overflow.Prefix101001SeventhShortSlices5","P196.Direct196Overflow.Prefix101001SeventhShortSlices6","P196.Direct196Overflow.Prefix101001SeventhShortSlices7","P196.Direct196Overflow.Prefix101001SeventhShortSlices8","P196.Direct196Overflow.Prefix101001SeventhShortSlices9","P196.Direct196Overflow.Prefix101001SeventhShort","P196.Direct196Overflow.Prefix101001Seventh","P196.Direct196Overflow.SeventhBoundary","P196.Direct196Overflow.ZeroGapCoverage","P196.Direct196Overflow.ZeroGap196","P196.Direct196Overflow.ZeroGapBImageWidth","P196.Direct196Overflow.ZeroGap196Strong","P196.Direct196Overflow.ZeroGapBSecond","P196.Direct196Overflow.ZeroGapBSecondActual","P196.Direct196Overflow.ZeroGapASecond","P196.Direct196Overflow.ZeroGapASecondActual","P196.Direct196Overflow.AOddSourceHistory","P196.Agent107FoldedTransducer.Agent107TransducerDefs","P196.Direct196Overflow.AFourthColumnObstruction","P196.Direct196Overflow.ANongrowthEntry","P196.Foundations.PeriodObstructions","P196.Agent2OverflowFibers.Agent2OverflowActual","P196.Direct196Overflow.AOddSourcePrefix","P196.Direct196Overflow.RegularInverse","P196.Direct196Overflow.ReflectedRun","P196.Direct196Overflow.ZeroGapBValue","P196.Direct196Overflow.ZeroGapAValue","P196.Direct196Overflow.ZeroGapAFull","P196.PaperEvenProfiles.Main","P196.Direct196Overflow.ZeroGapAFirstHit","P196.Direct196Overflow.ZeroGapBFull","P196.Direct196Overflow.ZeroGapANine","P196.Agent107FoldedTransducer.Agent107TransducerPath","P196.Agent107FoldedTransducer.Agent107TransducerOutput","P196.Foundations.ActualWordBridge","P196.Foundations.PrefixSemantics","P196.Foundations.IncomingCarry","P196.Foundations.Agent1RepeatedBlock","P196.Foundations.Agent1RepeatedBlockContext","P196.Foundations.Agent1PeriodicDigits","P196.Foundations.Agent1PeriodicSlices","P196.Foundations.Agent1PeriodicGuard","P196.Foundations.Agent1PeriodicGuardFacts","P196.Foundations.Agent1PeriodicOuterStrip","P196.Foundations.Agent1PeriodicCenterStrip","P196.Foundations.Agent1PeriodicQuotient","P196.Foundations.Agent1PeriodicParity","P196.Foundations.Agent1PeriodicPositivity","P196.Foundations.Agent1PeriodicValidity","P196.Foundations.Agent1PeriodicZeroPeriod","P196.Foundations.Agent1PeriodicZeroNumeric","P196.Drafts.Agent3TwoHistory.InverseFibers","P196.Drafts.Agent3PrefixContraction.PathCounts","P196.Drafts.Agent3TwoHistory.WordBridge","P196.Drafts.Agent3TwoHistory.ActualWords","P196.Drafts.Agent7OddNooverflowFibers.SharpMaximum","P196.Drafts.Agent9NooverflowHorizon.Agent9HorizonDefinitions","P196.Drafts.Agent9NooverflowHorizon.Agent9HorizonCounts","P196.Direct196Overflow.RegularFullOddOverflow","P196.Direct196Overflow.ReflectedANine","P196.Direct196Overflow.ReflectedANineActual","P196.Direct196Overflow.RegularQuotient","P196.Direct196Overflow.RegularPrefixGuard","P196.Direct196Overflow.ReflectedANineGuarded","P196.Direct196Overflow.ReflectedANineEntrance","P196.Direct196Overflow.AOddSourceExclusion","P196.Direct196Overflow.AFirstHitReducedCoverage","P196.Direct196Nongrowth.FirstHitReduction","P196.Agent1PeriodicEighteenReturn.RunAncestry","P196.Drafts.Agent7RunPopulationRenewal.AncestryExtinction","P196.PaperLowCenters.Step","P196.PaperLowCenters.CentralAncestry","P196.PaperLowCenters.Recurrence","P196.PaperLowCenters.Quantitative","P196.Direct196Nongrowth.LastGrowthWindow","P196.Direct196Nongrowth.GlobalFrontier","P196.Direct196Nongrowth.Scalar","P196.Direct196Nongrowth.Profiles","P196.Direct196Nongrowth.Double","P196.Direct196Nongrowth.DoubleProfiles","P196.Direct196Nongrowth.Actual","P196.Direct196Nongrowth.ProfiledFrontier","P196.Direct196Nongrowth.ActualTwo","P196.Direct196Nongrowth.Triple","P196.Direct196Nongrowth.TripleProfiles","P196.Direct196Nongrowth.ActualFour","P196.Direct196Nongrowth.FullProfiledFrontier","P196.Direct196Nongrowth.FourEntry","Actual196FirstHitIncomingHeadDispatchCore","Actual196OuterTenTemporalEntryCore","Actual196FirstHitIncomingElevenTemporalCore","Actual196FirstHitElevenReturnSourceSevenCore","P196.Actual196BSecondNongrowingElevenAncestryCore","P196.Actual196BSecondNongrowingRootOneGrowingRestriction","P196.Actual196BSecondNongrowingRootOneNongrowingUniqueness","P196.Actual196BSecondNongrowingRootOneLowReturnObstruction","P196.Actual196BSecondNongrowingRootOneThreeStepMode","P196.Actual196BSecondNongrowingRootOneLowFourStepMode","P196.Actual196FourteenSourceEighteenBranch","P196.Actual196FourteenSourceEighteenModes","P196.Actual196FourteenSourceEighteenRestriction","P196.Actual196FourteenSourceEighteenZeroRestriction","P196.Actual196BSecondNongrowingRootOneLowFourthRowShape","P196.Actual196BSecondNongrowingRootOneLowZeroFifthRow","P196.Actual196BSecondNongrowingRootOneLowFifthContinuation","P196.Actual196BSecondNongrowingRootOneLowFifthFirstPort","P196.Actual196FourteenSourceNineReturnSlice01","P196.Actual196FourteenSourceNineReturnSlice02","P196.Actual196FourteenSourceNineReturnSlice03","P196.Actual196FourteenSourceNineReturnSlice04","P196.Actual196FourteenSourceNineReturnSlice05","P196.Actual196FourteenSourceNineReturnSlice06","P196.Actual196FourteenSourceNineReturnSlice07","P196.Actual196FourteenSourceNineReturnSlice08","P196.Actual196FourteenSourceEighteenZeroReturnStructure","P196.Actual196ThreeTwoObstruction","Actual196FirstHitElevenFourteenThirdCore","OneTenLow011High100NextPorts","OneTenEightSeventeenNinePhase","NineZeroLowFutureTransition","SeventeenOneNineNineFuture25","SeventeenOneNineNineFuture26","FutureNineFrame","SeventeenOneColumn24Scalar","SeventeenOneFuture24","SeventeenOneHistory24","SeventeenOneNineNineColumn26","FutureNineSevenTransition","NineMatchedAncestorPorts","FutureNineTwoObstruction","SeventeenOneColumn25","SeventeenOneHistory25","SeventeenOneNineNineAncestor26","SeventeenOneNineNinePorts26","SeventeenOneU26OneForward27","SeventeenU26NineForward27","UniformNineEntry","FutureNineTwoTransition","FutureNineFourTransition","FourReentryNoExit","ElevenUpperMismatchTransition","UpperMismatchOneSuccessor","NinePhaseElevenPorts","NormalMatchedOneSuccessor","UniformOneBoundary","TwelveStateExitRestriction","TwelveSixPortExclusion","TwelveThreeRowSupport","LowNineSevenTransition","SixNineZeroReturn","LowNineSixteenTransition","ActualAncestorPhaseClosure","OneTenEightSeventeenFullPhase","EightSeventeenExitPorts","OneTenEightSeventeenFullPhaseBExit","EightSeventeenMatchedExitConnection","EightSeventeenFourteenMatchedReturn","EightSeventeenFourteenInterior","OneEightLow111Corridor","OneEightLow111LowerReturn","HeadTenTransientPositiveReturn","HeadTenTransientReflectedCarries","OneEightLow111Complete31FirstHitJoinCore","OneEightLow111FirstHitOddHighNineCorridorCore","OneEightLow111FirstHitLeadingHighBoundaryCore","OneEightLow111FirstHitFourteenNineCorridorCore","OneEightLow111FirstHitLowBeforeHighSwitchCore","OneEightLow111FirstHitLowHighSmallPrefixCore","OneEightLow111SelectedLastThreeHighOrderCore","OneEightLow111FirstHitGrowingSmallPrefixCore","OneEightLow111FirstHitHeadElevenSmallPrefixCore"]
ORIGINAL_ACCEPTED_ARCHIVES = json.loads("{\"gate5\":{\"artifact_id\":17791409213,\"download_limit_bytes\":268435456,\"format\":\"zip\",\"kind\":\"artifact\",\"run_id\":51645671927,\"sha256\":\"700001ca093e50b65f101d81082a78d9bedc279dae6e02f6613b0f926085f10a\",\"source_commit\":\"5f7ca5743b0879454e566107c80a7f2755373e4e\",\"bytes\":24217736,\"computed_archive_git_blob\":\"a29033b8f3e71f12cd051531b3ce12f43e9e75ee\",\"prior_physical_observation\":\"Exact original archive recorded as verified in bd46a256 physical recovery; no new archive read in this task.\",\"repository\":\"taco-jpg/p196-algorithm\",\"archive_get_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/17791409213/zip\",\"expected_artifact_name\":\"direct196-b-dependency-closure-51645671927-1\",\"expected_run_attempt\":1},\"eight\":{\"commit\":\"994712f9e5bcc3263016072bfced4e5660d4b88f\",\"download_limit_bytes\":16777216,\"format\":\"zip\",\"kind\":\"repository_file\",\"path\":\"research/checkpoints/serotine11-entry-refinements-20261224/recovery/hosted_missing_eight_20261224_lean_environment.zip\",\"sha256\":\"e76ce53686a18f5458520bba684b6333da5486dfb53ddc9cbeecbe11aa7be79d\",\"bytes\":3996077,\"computed_archive_git_blob\":\"8470abbc886f05baad2ebe3e8ddd2edfecf7f433\",\"prior_physical_observation\":\"Exact original archive recorded as verified in bd46a256 physical recovery; no new archive read in this task.\"},\"r11_objects\":{\"commit\":\"aac9239b7408b7cf26e9f2349c2da48ac94bc526\",\"download_limit_bytes\":16777216,\"format\":\"zip\",\"kind\":\"repository_file\",\"path\":\"research/checkpoints/serotine11-first-hit/checked_objects_20261224.zip\",\"sha256\":\"9ae6ebf0a573ca5fdf854875a43329e364cd67a590dcad2e7ca73dd89c377d05\",\"bytes\":1181005,\"computed_archive_git_blob\":\"a40925fba6af9b4e72c16e27f80b3ba26d55e496\",\"prior_physical_observation\":\"Exact original archive recorded as verified in bd46a256 physical recovery; no new archive read in this task.\"},\"r1_initial\":{\"kind\":\"repository_file\",\"commit\":\"47acf2bdf443d84f8ba7bb4960ad210441a4765a\",\"path\":\"research/checkpoints/serotine1-nongrowth/verified_objects.zip\",\"format\":\"zip\",\"download_limit_bytes\":16777216,\"bytes\":653531,\"sha256\":\"81fe9067383b18dcffa311dce281210944d08285cd65a0f31d6f34fa522814bb\",\"computed_archive_git_blob\":\"c4de87bb6d8bc4468ed3a8269aa5b21b8b56acf8\",\"original_manifest\":{\"bytes\":10547,\"sha256\":\"493015b355154f726f24896386b666581a7441400701f6a10cc3db64028a1210\",\"git_blob_sha1\":\"b74ee352b4cec95ae251c2c1c99b95441d175543\",\"mode\":\"100644\"},\"original_metadata_qualification\":\"Immutable directory leaf and original verified-object archive metadata whole-read. No current ZIP payload inspection.\",\"current_transport_observation\":{\"capture\":{\"bytes\":45058,\"sha256\":\"6bdee468595b88a7c1d5acadb0dfa0c693500498a4223280cababe556605824d\",\"git_blob_sha1\":\"9f4fa81f9c7c2741ca90481fd57fd794a417bdd7\",\"mode\":\"100644\"},\"inventory\":{\"bytes\":29131,\"sha256\":\"ae96c4e82ec1dddd0e8bc90812707afd0547d492b4f6a59d987ca2e9f182e131\",\"git_blob_sha1\":\"dadee8e5eefa76eae48c0eccbcae827bf2f85117\",\"mode\":\"100644\"}},\"qualification\":\"Exact original ZIP and selected member bytes were observed in the fixed DATA capture; no provider recompilation or replay.\"},\"r1_continuation2\":{\"kind\":\"repository_file\",\"commit\":\"95f9e022168988a7000d9f2a4f1c32d2cd621673\",\"path\":\"research/checkpoints/serotine1-nongrowth/continuation2_objects.zip\",\"format\":\"zip\",\"download_limit_bytes\":16777216,\"bytes\":87798,\"sha256\":\"b82dafc63266206d6613a75ff9f39db0ac6e83b99b0ddd183e2fc27f5c6eac8b\",\"computed_archive_git_blob\":\"9088cb85eba8f6bea736dbfc9c691c99b64af4c5\",\"original_manifest\":{\"bytes\":7046,\"sha256\":\"5b3ab2528512fa3923048fb77a75d4937e5461ead189ea3371ce5bfa808ef9dd\",\"git_blob_sha1\":\"5fcdff6c801f6006d14724c19ff2ca11e7e51c0f\",\"mode\":\"100644\"},\"original_acceptance\":{\"bytes\":1697,\"sha256\":\"10b94eaa3aa8ff347bb1b995659ea121182e0c8ea4cb1c09ccf0faf6b2e8700c\",\"git_blob_sha1\":\"e34bb8641527ce1f2eea994d8c52182f79655766\",\"mode\":\"100644\"},\"original_metadata_qualification\":\"Archive manifest was compiled/pending at publication; later exact same Triple object is accepted by the separately pinned original official replay and imported audit. FourStepControl is not selected.\",\"current_transport_observation\":{\"capture\":{\"bytes\":45058,\"sha256\":\"6bdee468595b88a7c1d5acadb0dfa0c693500498a4223280cababe556605824d\",\"git_blob_sha1\":\"9f4fa81f9c7c2741ca90481fd57fd794a417bdd7\",\"mode\":\"100644\"},\"inventory\":{\"bytes\":29131,\"sha256\":\"ae96c4e82ec1dddd0e8bc90812707afd0547d492b4f6a59d987ca2e9f182e131\",\"git_blob_sha1\":\"dadee8e5eefa76eae48c0eccbcae827bf2f85117\",\"mode\":\"100644\"}},\"qualification\":\"Exact original ZIP and selected member bytes were observed in the fixed DATA capture; no provider recompilation or replay.\"}}")
FIXED_HISTORICAL_JSON_OBJECTS = json.loads("{\"P196.Actual196BSecondNongrowingElevenAncestryCore\":{\"schema\":\"p196.hosted-registry-recovery.complete-prefix-capture.v1\",\"part\":{\"order\":1,\"commit\":\"33947b41674dde093c6e52c64480a14d42649f49\",\"path\":\"research/checkpoints/serotine90-zero-gap-predecessor/original598-hosted-disabled-adapter/carriers/git/c4746bac82baf20366af0b9e2a5ac0157d30b615.bin\",\"bytes\":411052,\"sha256\":\"fb67018757e060e08ec5538e355e1e481b22c6be3a92cfe98a001762142816e4\",\"git_blob_sha1\":\"c4746bac82baf20366af0b9e2a5ac0157d30b615\"},\"member\":\"gate/payload/lib/P196/Actual196BSecondNongrowingElevenAncestryCore.olean\",\"encoded\":{\"bytes\":130400,\"sha256\":\"5b10a12a4b48b0078434f1832d985bcc054ff9e810013f02af78992082cf5374\",\"git_blob_sha1\":\"b47e136f3ade168b955a2d9662e41cb6cad471a2\"},\"compressed\":{\"bytes\":97800,\"sha256\":\"043084843176ba05e08cf1d3e17672f00d7a3c272461ff3efa3f42f222aa97d0\",\"git_blob_sha1\":\"b8f0a1eea5eec8b356944c682510326ddd406001\"},\"raw\":{\"bytes\":299856,\"sha256\":\"82a9c6217eac00b101e62a3030e32f517a16da23fce4a5a3498f3541ba11c29f\",\"git_blob_sha1\":\"61921936c27b2a16dfebecf7eb9d02d3d70661c6\"}},\"P196.Actual196BSecondNongrowingRootOneGrowingRestriction\":{\"schema\":\"P196_CORE11_ORIGINAL_GROWING_PAIR_OPAQUE_ENCODED_COPY_V1\",\"part\":{\"order\":1,\"commit\":\"33947b41674dde093c6e52c64480a14d42649f49\",\"path\":\"research/checkpoints/serotine90-zero-gap-predecessor/original598-hosted-disabled-adapter/carriers/git/dbba8e0108c57c74a437e8898d70497c091f048a.bin\",\"bytes\":557715,\"sha256\":\"3701aabf7cf907d8a1a17108c2a28f1eae09495ca68a075b1f0ab9532be5de1f\",\"git_blob_sha1\":\"dbba8e0108c57c74a437e8898d70497c091f048a\"},\"member\":\"gate/payload/lib/P196/Actual196BSecondNongrowingRootOneGrowingRestriction.olean\",\"encoded\":{\"bytes\":552012,\"sha256\":\"d67eb76f92406435b428ede6df0ab938a998ae6cde59c20f5b938679ec5b294f\",\"git_blob_sha1\":\"4ff1069b80a18aaad1555dc1f10e330c13ad420a\"},\"compressed\":{\"bytes\":414007,\"sha256\":\"0d31022d758edac1d95bb16711b69b3e92a20446780d91e26d9ae8ccf2c075d0\",\"git_blob_sha1\":\"c7dcfedc4844c8e8f8adf6933efd6f20c81ce719\"},\"raw\":{\"bytes\":1229224,\"sha256\":\"3be63747c0d0d837fc088b9c567e4454b248a01b3ea9e472303babe3d0f25c88\",\"git_blob_sha1\":\"752f32150cbeb521015ee432f8ced1e594b067e0\"}},\"P196.Actual196BSecondNongrowingRootOneNongrowingUniqueness\":{\"schema\":\"p196.core12.unchanged-original-record-copy.v1\",\"part\":{\"order\":1,\"commit\":\"33947b41674dde093c6e52c64480a14d42649f49\",\"path\":\"research/checkpoints/serotine90-zero-gap-predecessor/original598-hosted-disabled-adapter/carriers/git/9553654c349ff78db17d57e9d4faa1a5a0806240.bin\",\"bytes\":577196,\"sha256\":\"f4cc0d504416143e6cdff85ce6875eecb1982981548970e2eb798869dcd4c713\",\"git_blob_sha1\":\"9553654c349ff78db17d57e9d4faa1a5a0806240\"},\"member\":\"gate/payload/lib/P196/Actual196BSecondNongrowingRootOneNongrowingUniqueness.olean\",\"encoded\":{\"bytes\":425596,\"sha256\":\"574383607a37dd66237c657a363fc1aaa4fd8db61ddf21f2e9e7672ee083751a\",\"git_blob_sha1\":\"0b2d1504762239568e51ef68ca2d8081ab81d4d7\"},\"compressed\":{\"bytes\":319197,\"sha256\":\"5bb1d5c1553f0c9e14f48c57bd28557b8d731cbaf247930d4dacb08af0277e3e\",\"git_blob_sha1\":\"e276e8ef31f7029bc1797379e9431aefc57ca954\"},\"raw\":{\"bytes\":960072,\"sha256\":\"8f1508e05d527aab38decf6ed348728174fb7673fa74b807aaae614a9b4c381b\",\"git_blob_sha1\":\"70edbcd7b8aa9fe98fa2eb2fe03064f210ee464f\"}},\"P196.Actual196BSecondNongrowingRootOneLowReturnObstruction\":{\"schema\":\"p196.hosted-registry-recovery.complete-prefix-capture.v1\",\"part\":{\"order\":1,\"commit\":\"33947b41674dde093c6e52c64480a14d42649f49\",\"path\":\"research/checkpoints/serotine90-zero-gap-predecessor/original598-hosted-disabled-adapter/carriers/git/d48636bd77dd28ae9276950bc1c36d90e99717ca.bin\",\"bytes\":1138788,\"sha256\":\"e0943df59f0a9b20b9648368b179ed615f049a21fa4439407c8532b060ccca63\",\"git_blob_sha1\":\"d48636bd77dd28ae9276950bc1c36d90e99717ca\"},\"member\":\"gate/payload/lib/P196/Actual196BSecondNongrowingRootOneLowReturnObstruction.olean\",\"encoded\":{\"bytes\":483352,\"sha256\":\"601f6407dd60b87c631855b35c02dfa51e7bccfbf398259a03568047cb7b43c4\",\"git_blob_sha1\":\"aa76e5bf10a9ec655af3a5c6a019fdef04223cae\"},\"compressed\":{\"bytes\":362514,\"sha256\":\"363edbfd083296891d349aa7910dfed49f828208313f6dca3776e940c364cb99\",\"git_blob_sha1\":\"52507815da3beeab07f991dc9faeac89979fa52b\"},\"raw\":{\"bytes\":1072848,\"sha256\":\"950c69d6335321ba82683094f2c881830145b1fd8a23ce29dbdc639df2d227db\",\"git_blob_sha1\":\"92742476bbd4a8f21bd40543cafc18b31bbe10c3\"}},\"P196.Actual196BSecondNongrowingRootOneThreeStepMode\":{\"schema\":\"p196.hosted-registry-recovery.complete-prefix-capture.v1\",\"part\":{\"order\":1,\"commit\":\"33947b41674dde093c6e52c64480a14d42649f49\",\"path\":\"research/checkpoints/serotine90-zero-gap-predecessor/original598-hosted-disabled-adapter/carriers/git/98424e586773adf42dceb2cd3194962188e56f85.bin\",\"bytes\":1356909,\"sha256\":\"aec0a785770075cc22ac6af31a17aac341647ef0819ff98f39ec4a8e5b7af5ce\",\"git_blob_sha1\":\"98424e586773adf42dceb2cd3194962188e56f85\"},\"member\":\"gate/payload/lib/P196/Actual196BSecondNongrowingRootOneThreeStepMode.olean\",\"encoded\":{\"bytes\":537868,\"sha256\":\"698646ca18bee0b2613e7bee976f7ed28ce2fd9ae5e826edaedaac038f6417f9\",\"git_blob_sha1\":\"edc1fa5863576c7a6ef49bec46400c1642c0a357\"},\"compressed\":{\"bytes\":403399,\"sha256\":\"cc6a01528303be99b5be80b3372c77f2e86299db3e343c1631e4a8aa76d48d04\",\"git_blob_sha1\":\"45957be905feb97b8025ccc22b93b03fe0848ab0\"},\"raw\":{\"bytes\":1195968,\"sha256\":\"03b6836484317f5eb373e809b25330b292361eabde033c6182a520d54eda4d40\",\"git_blob_sha1\":\"f61752d77e1fa16072c99005044db50729f99832\"}},\"P196.Actual196BSecondNongrowingRootOneLowFourStepMode\":{\"schema\":\"p196.hosted-registry-recovery.complete-prefix-capture.v1\",\"part\":{\"order\":1,\"commit\":\"33947b41674dde093c6e52c64480a14d42649f49\",\"path\":\"research/checkpoints/serotine90-zero-gap-predecessor/original598-hosted-disabled-adapter/carriers/git/98424e586773adf42dceb2cd3194962188e56f85.bin\",\"bytes\":1356909,\"sha256\":\"aec0a785770075cc22ac6af31a17aac341647ef0819ff98f39ec4a8e5b7af5ce\",\"git_blob_sha1\":\"98424e586773adf42dceb2cd3194962188e56f85\"},\"member\":\"gate/payload/lib/P196/Actual196BSecondNongrowingRootOneLowFourStepMode.olean\",\"encoded\":{\"bytes\":507752,\"sha256\":\"ae72a915bc360557208199bcc8267a820295a4ab0a14c5c6014307f984ed2e96\",\"git_blob_sha1\":\"a086459576f0413b26b4bbfed516c33db9a8a17c\"},\"compressed\":{\"bytes\":380814,\"sha256\":\"24c844849e520ef298b4e102df110b2ec68525406f1b255d9ba96aab8ee5ed62\",\"git_blob_sha1\":\"fe5412192bf90324311b6986bdab512b4ed142ba\"},\"raw\":{\"bytes\":1126112,\"sha256\":\"79c86cd6b0982f0687d80505781cbf341825f0b794359ba78adb3ddb27f6b949\",\"git_blob_sha1\":\"d61a8302f09f8307e8e62cd10001c395f679dbc9\"}},\"P196.Actual196BSecondNongrowingRootOneLowFourthRowShape\":{\"schema\":\"p196.hosted-registry-recovery.complete-prefix-capture.v1\",\"part\":{\"order\":1,\"commit\":\"33947b41674dde093c6e52c64480a14d42649f49\",\"path\":\"research/checkpoints/serotine90-zero-gap-predecessor/original598-hosted-disabled-adapter/carriers/git/ea0404f131dd3d235e7a7bcc9947e386ea7a9bce.bin\",\"bytes\":2225865,\"sha256\":\"7e38ea2dd45d7dfbe301b0008ae75db8604d3b12deabdc7569f1d26f7f6a2e52\",\"git_blob_sha1\":\"ea0404f131dd3d235e7a7bcc9947e386ea7a9bce\"},\"member\":\"gate/payload/lib/P196/Actual196BSecondNongrowingRootOneLowFourthRowShape.olean\",\"encoded\":{\"bytes\":216744,\"sha256\":\"d21f159d3163d491a4c246d33cceb6feb3026139e4566dbf6f6da559a8a5bd99\",\"git_blob_sha1\":\"12e29b5b6db193e6ed68af4c5b2a402776b27a7a\"},\"compressed\":{\"bytes\":162557,\"sha256\":\"7fab4d55ddd2fa83243d93e293df459b48638ed4e091e8107047cecf5cc93d37\",\"git_blob_sha1\":\"e78ce122fa0544ddb96b61a27b07a7c769d9126e\"},\"raw\":{\"bytes\":481072,\"sha256\":\"b933d95d2d49fd6dd10c68a05fa0cb966dca71917091dda3a6169db58a07c5d9\",\"git_blob_sha1\":\"ca596727dc42bf4214dd0c6f157582982c279484\"}},\"P196.Actual196BSecondNongrowingRootOneLowZeroFifthRow\":{\"schema\":\"p196.hosted-registry-recovery.complete-prefix-capture.v1\",\"part\":{\"order\":1,\"commit\":\"33947b41674dde093c6e52c64480a14d42649f49\",\"path\":\"research/checkpoints/serotine90-zero-gap-predecessor/original598-hosted-disabled-adapter/carriers/git/ea0404f131dd3d235e7a7bcc9947e386ea7a9bce.bin\",\"bytes\":2225865,\"sha256\":\"7e38ea2dd45d7dfbe301b0008ae75db8604d3b12deabdc7569f1d26f7f6a2e52\",\"git_blob_sha1\":\"ea0404f131dd3d235e7a7bcc9947e386ea7a9bce\"},\"member\":\"gate/payload/lib/P196/Actual196BSecondNongrowingRootOneLowZeroFifthRow.olean\",\"encoded\":{\"bytes\":611984,\"sha256\":\"9df8ef1fb6ac6e5a0c4ac0023b398c8622e7812e7e1d80607dffa66d6cb8eb25\",\"git_blob_sha1\":\"3eb8d45caee9a3f03ba960922b2601f0cb7558d8\"},\"compressed\":{\"bytes\":458987,\"sha256\":\"9d64b5766accf5b5659f11b101aea8ac9763effa8eb0d7217d728ee43be251d7\",\"git_blob_sha1\":\"0d1b567db0f96af652d6da2dead676adfb401663\"},\"raw\":{\"bytes\":1363640,\"sha256\":\"04eeb5de442a6748474e5e3555f5e4bf492990441173ccbb7917b2055fa36e21\",\"git_blob_sha1\":\"6057cdc4af06afb565b8c2d954003a0028f3854e\"}},\"P196.Actual196BSecondNongrowingRootOneLowFifthContinuation\":{\"schema\":\"p196.hosted-registry-recovery.complete-prefix-capture.v1\",\"part\":{\"order\":1,\"commit\":\"33947b41674dde093c6e52c64480a14d42649f49\",\"path\":\"research/checkpoints/serotine90-zero-gap-predecessor/original598-hosted-disabled-adapter/carriers/git/8009b83216df7e4c9aed60ed84709bad98b03418.bin\",\"bytes\":1410007,\"sha256\":\"34854d01342617576acdc21dd351e80c218c36b34e84d287b02c2264b7d58be1\",\"git_blob_sha1\":\"8009b83216df7e4c9aed60ed84709bad98b03418\"},\"member\":\"gate/payload/lib/P196/Actual196BSecondNongrowingRootOneLowFifthContinuation.olean\",\"encoded\":{\"bytes\":621872,\"sha256\":\"94420b30c7882306d7fe7fcdff1969790c57039bcd221fd3f3be5e1704459c04\",\"git_blob_sha1\":\"8c809a55f19284e7c392f1f39a0a7ec61fe654fb\"},\"compressed\":{\"bytes\":466402,\"sha256\":\"a546e19e7e65c192e1c413197e00e7639852d68eb6ce69bf88312ab1ed3c1820\",\"git_blob_sha1\":\"d53d23c46449f4a0f67348371914d797233b879f\"},\"raw\":{\"bytes\":1380384,\"sha256\":\"617cc9509b26a5a26f3a5f679c27548489c47ec852dfa70611c10512a3585763\",\"git_blob_sha1\":\"09a8a9b72da4efad047daad3d0206cfa1ec48f28\"}},\"P196.Actual196BSecondNongrowingRootOneLowFifthFirstPort\":{\"schema\":\"p196.hosted-registry-recovery.complete-prefix-capture.v1\",\"part\":{\"order\":1,\"commit\":\"33947b41674dde093c6e52c64480a14d42649f49\",\"path\":\"research/checkpoints/serotine90-zero-gap-predecessor/original598-hosted-disabled-adapter/carriers/git/8009b83216df7e4c9aed60ed84709bad98b03418.bin\",\"bytes\":1410007,\"sha256\":\"34854d01342617576acdc21dd351e80c218c36b34e84d287b02c2264b7d58be1\",\"git_blob_sha1\":\"8009b83216df7e4c9aed60ed84709bad98b03418\"},\"member\":\"gate/payload/lib/P196/Actual196BSecondNongrowingRootOneLowFifthFirstPort.olean\",\"encoded\":{\"bytes\":250932,\"sha256\":\"f501392dca3193046a3dfe299fe36cdc1addccfca621b314eb4fabfecd14d25d\",\"git_blob_sha1\":\"0bfce61f60d9c959cfd543b523ea9e0d940055eb\"},\"compressed\":{\"bytes\":188198,\"sha256\":\"df87865c2a932d74627c456b4a6c1eed7a869a00aaa94b5e27915863b9783e60\",\"git_blob_sha1\":\"8dd7795d8c1a402afcdd3f8283e2630abf1e6ded\"},\"raw\":{\"bytes\":560720,\"sha256\":\"40c0a6eb2851ecfc13fb95022cba4f5dc8c57f3c7542bb973dbcb20781920e23\",\"git_blob_sha1\":\"8d8e68b942b94b06c7afeebc8529628609603f12\"}}}")
TARGETS = json.loads("[{\"module\":\"Actual196FirstHitFourteenReturnBoundaryCore\",\"source_pin\":[11141,\"ac4be316a2936c9c7c88d1d140237233f8a731fef9bf6dca90f240a030c55f49\"],\"source_git_sha1\":\"be98a993720136169f9eee80a890a2f4433a174d\",\"source_imports\":[\"Actual196FirstHitElevenFourteenThirdCore\",\"OneEightLow111FirstHitHeadElevenSmallPrefixCore\"],\"source_commands\":[\"#check Direct196Nongrowth.FirstHitFourteenReturnBoundary.same_profiled_fourteen_return_boundary\",\"#print axioms Direct196Nongrowth.FirstHitFourteenReturnBoundary.same_profiled_fourteen_return_boundary\",\"#check Direct196Nongrowth.FirstHitFourteenReturnBoundary.first_hit_full_fourteen_profiled_boundary_cases\",\"#print axioms Direct196Nongrowth.FirstHitFourteenReturnBoundary.first_hit_full_fourteen_profiled_boundary_cases\",\"#check Direct196Nongrowth.FirstHitFourteenReturnBoundary.not_conjecture_iff_full_fourteen_profiled_boundary_frontier\",\"#print axioms Direct196Nongrowth.FirstHitFourteenReturnBoundary.not_conjecture_iff_full_fourteen_profiled_boundary_frontier\"],\"source_queries\":[[\"check\",\"Direct196Nongrowth.FirstHitFourteenReturnBoundary.same_profiled_fourteen_return_boundary\"],[\"axioms\",\"Direct196Nongrowth.FirstHitFourteenReturnBoundary.same_profiled_fourteen_return_boundary\"],[\"check\",\"Direct196Nongrowth.FirstHitFourteenReturnBoundary.first_hit_full_fourteen_profiled_boundary_cases\"],[\"axioms\",\"Direct196Nongrowth.FirstHitFourteenReturnBoundary.first_hit_full_fourteen_profiled_boundary_cases\"],[\"check\",\"Direct196Nongrowth.FirstHitFourteenReturnBoundary.not_conjecture_iff_full_fourteen_profiled_boundary_frontier\"],[\"axioms\",\"Direct196Nongrowth.FirstHitFourteenReturnBoundary.not_conjecture_iff_full_fourteen_profiled_boundary_frontier\"]],\"source_relative_path\":\"Actual196FirstHitFourteenReturnBoundaryCore.lean\",\"source_archive_path\":\"source/Actual196FirstHitFourteenReturnBoundaryCore.lean.txt\",\"audit_pin\":[248648,\"53be9cf2c06aee49050e1b5d1d089eb7d0b4229f600e59f8140f692f94e40372\"],\"audit_git_sha1\":\"9e9d08960c2e0ccc8f1c6f537b99cda0ca6e9c26\",\"audit_imports\":[\"Actual196FirstHitFourteenReturnBoundaryCore\"],\"audit_commands\":[\"#check Direct196Nongrowth.FirstHitFourteenReturnBoundaryLiteralAudit.same_profiled_fourteen_return_boundary_literal\",\"#print axioms Direct196Nongrowth.FirstHitFourteenReturnBoundaryLiteralAudit.same_profiled_fourteen_return_boundary_literal\",\"#check Direct196Nongrowth.FirstHitFourteenReturnBoundaryLiteralAudit.first_hit_full_fourteen_profiled_boundary_cases_literal\",\"#print axioms Direct196Nongrowth.FirstHitFourteenReturnBoundaryLiteralAudit.first_hit_full_fourteen_profiled_boundary_cases_literal\",\"#check Direct196Nongrowth.FirstHitFourteenReturnBoundaryLiteralAudit.not_conjecture_iff_full_fourteen_profiled_boundary_frontier_literal\",\"#print axioms Direct196Nongrowth.FirstHitFourteenReturnBoundaryLiteralAudit.not_conjecture_iff_full_fourteen_profiled_boundary_frontier_literal\"],\"audit_queries\":[[\"check\",\"Direct196Nongrowth.FirstHitFourteenReturnBoundaryLiteralAudit.same_profiled_fourteen_return_boundary_literal\"],[\"axioms\",\"Direct196Nongrowth.FirstHitFourteenReturnBoundaryLiteralAudit.same_profiled_fourteen_return_boundary_literal\"],[\"check\",\"Direct196Nongrowth.FirstHitFourteenReturnBoundaryLiteralAudit.first_hit_full_fourteen_profiled_boundary_cases_literal\"],[\"axioms\",\"Direct196Nongrowth.FirstHitFourteenReturnBoundaryLiteralAudit.first_hit_full_fourteen_profiled_boundary_cases_literal\"],[\"check\",\"Direct196Nongrowth.FirstHitFourteenReturnBoundaryLiteralAudit.not_conjecture_iff_full_fourteen_profiled_boundary_frontier_literal\"],[\"axioms\",\"Direct196Nongrowth.FirstHitFourteenReturnBoundaryLiteralAudit.not_conjecture_iff_full_fourteen_profiled_boundary_frontier_literal\"]],\"audit_relative_path\":\"Actual196FirstHitFourteenReturnBoundaryCoreAudit.lean\",\"audit_archive_path\":\"source/Actual196FirstHitFourteenReturnBoundaryCoreAudit.lean.txt\",\"literal_declarations\":3,\"public_theorem_declarations\":3,\"predicate_declarations\":5,\"object_relative_path\":\"Actual196FirstHitFourteenReturnBoundaryCore.olean\",\"required_leaf_stage_order\":[\"compile\",\"default_replay\",\"full_literal_audit\"],\"required_leaf_stage_count\":3,\"source_review_blob\":\"697d196de04731e185c327f92a11226da6b574af\",\"source_review_scope\":\"Genuine Root797204/18 complete original9/7/0 source/full-literal review. All SAME selected witnesses and whole parent outputs retained; no source or old proof suite is repeated here.\",\"source_status\":\"GENUINE_CURRENT_SOURCE_REVIEW_PASSED_NATIVE_PENDING\",\"provider_scope\":{\"accepted\":241,\"pending\":0,\"targets\":1,\"nodes\":242,\"standard_runtime_roots\":[\"Std\"],\"provider_execution_permitted\":false},\"enabled\":false,\"activation_authority\":\"NONE_DISABLED_DESCRIPTOR_ONLY\",\"source_path\":\"Actual196FirstHitFourteenReturnBoundaryCore.lean\",\"audit_path\":\"Actual196FirstHitFourteenReturnBoundaryCoreAudit.lean\",\"source_publication\":\"4d5f5ebc771fb00b21133ac7f7e06554db4dd539\",\"source_review_publication\":\"4d5f5ebc771fb00b21133ac7f7e06554db4dd539\",\"source_review_path\":\"research/checkpoints/first-hit-fourteen-return-boundary-source/CURRENT_SOURCE_REVIEW.json\",\"source_origin_publication\":\"4d5f5ebc771fb00b21133ac7f7e06554db4dd539\",\"source_origin_root\":\"research/checkpoints/first-hit-fourteen-return-boundary-source\",\"source_origin\":{\"kind\":\"immutable_git_commit_path\",\"repository\":\"taco-jpg/p196-algorithm\",\"commit\":\"4d5f5ebc771fb00b21133ac7f7e06554db4dd539\",\"path\":\"research/checkpoints/first-hit-fourteen-return-boundary-source/source/Module.lean.txt\",\"blob_sha\":\"be98a993720136169f9eee80a890a2f4433a174d\",\"whole_read\":true,\"qualification\":\"Exact whole blob body and its immutable Git directory entry joined.\"},\"audit_origin\":{\"kind\":\"immutable_git_commit_path\",\"repository\":\"taco-jpg/p196-algorithm\",\"commit\":\"4d5f5ebc771fb00b21133ac7f7e06554db4dd539\",\"path\":\"research/checkpoints/first-hit-fourteen-return-boundary-source/source/ModuleLiteralAudit.lean.txt\",\"blob_sha\":\"9e9d08960c2e0ccc8f1c6f537b99cda0ca6e9c26\",\"whole_read\":true,\"qualification\":\"Exact whole blob body and its immutable Git directory entry joined.\"},\"source_review_origin\":{\"kind\":\"immutable_git_commit_path\",\"repository\":\"taco-jpg/p196-algorithm\",\"commit\":\"4d5f5ebc771fb00b21133ac7f7e06554db4dd539\",\"path\":\"research/checkpoints/first-hit-fourteen-return-boundary-source/CURRENT_SOURCE_REVIEW.json\",\"blob_sha\":\"697d196de04731e185c327f92a11226da6b574af\",\"whole_read\":true,\"qualification\":\"Exact whole blob body and its immutable Git directory entry joined.\"},\"canonical_source_filename\":\"Module.lean.txt\",\"canonical_literal_audit_filename\":\"ModuleLiteralAudit.lean.txt\",\"definition_declarations\":5,\"proposition_definition_declarations\":5,\"physical_audit_alias_qualification\":\"The exact published Module/ModuleLiteralAudit bodies will be copied unchanged to native Core/CoreAudit aliases only after both direct parents are actually admitted.\"}]")
STANDARD_PINS = (298950, "3ed3dbdaa60c313d25c44331f1cb4bb492d0053ae7ec79406fa106b2e7bae124")
LEAN_SHA = "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
CHECKER_REF = "e11f65c651edd58d68ba260015d2bfde5102cd7f"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
LIMITS = {"memory_bytes": 8 * 1024**3, "cpu_seconds": 600,
          "wall_seconds": 600, "stack_bytes": 64 * 1024**2,
          "output_file_bytes": 64 * 1024**2,
          "tooling_file_bytes": 512 * 1024**2, "cpu_count": 1}
RUNNER_BUDGET_NS = 750 * 10**9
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

def bind_fixed_historical_identity(raw, pin, label):
    bind_raw(raw, (pin["bytes"], pin["sha256"]), label)
    require(git_blob_sha1(raw) == pin["git_blob_sha1"],
            "Fixed historical Git identity differs: " + label)


def decode_fixed_historical_json(record, carrier, expected):
    module = record["module"]
    fixed = FIXED_HISTORICAL_JSON_OBJECTS.get(module)
    require(fixed is not None and record["encoding"] == "json-zlib-base64-file",
            "Unselected historical JSON object")
    require(record["parts"] == [fixed["part"]] and
            all(expected[key] == fixed["raw"][key]
                for key in ("bytes", "sha256", "git_blob_sha1")),
            "Fixed historical route or accepted raw identity changed")
    bind_fixed_historical_identity(carrier, fixed["part"], module + " original JSON carrier")
    document = unique_json(carrier)
    require(isinstance(document, dict) and document.get("schema") == fixed["schema"] and
            isinstance(document.get("files"), dict),
            "Original JSON file-carrier schema differs")
    safe_member(fixed["member"])
    entry = document["files"][fixed["member"]]
    require(isinstance(entry, dict) and entry.get("encoding") == "zlib+base64" and
            entry.get("bytes") == expected["bytes"] and
            entry.get("sha256") == expected["sha256"],
            "Original JSON raw identity differs")
    value = entry["data"]
    require(isinstance(value, str), "Original JSON file data is not text")
    encoded = value.encode("ascii", errors="strict")
    require(len(encoded) <= 16 * CHUNK, "Invalid bounded encoded historical object")
    bind_fixed_historical_identity(encoded, fixed["encoded"], module + " retained encoded object")
    compressed = base64.b64decode(encoded, validate=True)
    bind_fixed_historical_identity(compressed, fixed["compressed"], module + " retained compressed object")
    decoder = zlib.decompressobj(15)
    raw = decoder.decompress(compressed, expected["bytes"] + 1)
    require(decoder.eof and not decoder.unconsumed_tail and not decoder.unused_data,
            "Incomplete or extended original compressed stream")
    bind_fixed_historical_identity(raw, fixed["raw"], module + " original decoded accepted object")
    return raw


def validate_closed_manifest(closure, custody):
    names = [row["module"] for row in TARGETS]
    require(closure.get("schema") == "p196-closed-accepted-object-carriers-v1" and
            closure.get("complete") is True and closure.get("unresolved") == [],
            "Accepted remote object closure is incomplete")
    require(closure.get("physical_custody_sha256") == PHYSICAL_CUSTODY[1] and
            closure.get("target_order") == names, "Wrong original custody or target order")
    recorded = custody["objects"]
    require(len(recorded) == 257 and len({row["module"] for row in recorded}) == 257,
            "Wrong exact accepted-provider count")
    original = {row["module"]: row for row in recorded}
    require(len(SELECTED_PROVIDERS) == 241 and len(set(SELECTED_PROVIDERS)) == 241 and
            set(SELECTED_PROVIDERS) <= set(original), "Invalid fixed provider selection")
    expected = {name: original[name] for name in SELECTED_PROVIDERS}
    require(not set(names) & set(expected), "A selected new target was supplied as an accepted provider")
    carriers = closure["objects"]
    require(len(carriers) == 241 and len({row["module"] for row in carriers}) == 241 and
            {row["module"] for row in carriers} == set(expected), "Carrier provider union changed")
    require({row["module"] for row in carriers if row["encoding"] == "json-zlib-base64-file"} ==
            set(FIXED_HISTORICAL_JSON_OBJECTS), "Fixed ten historical JSON objects changed")
    for row in carriers:
        name = row["module"]
        module_path(name, ".olean")
        old = expected[name]
        require(old["binding_match"] is True and old["symlink"] is False and
                isinstance(old["bytes"], int) and 0 < old["bytes"] <= LIMITS["output_file_bytes"],
                "Original provider binding is not exact")
        require(row["encoding"] in ("gzip", "base64", "base64-gzip", "archive-member", "json-zlib-base64-file"),
                "Unsupported or unresolved carrier encoding")
        if name in FIXED_HISTORICAL_JSON_OBJECTS:
            fixed = FIXED_HISTORICAL_JSON_OBJECTS[name]
            require(row["encoding"] == "json-zlib-base64-file" and row["parts"] == [fixed["part"]] and
                    all(old[key] == fixed["raw"][key]
                        for key in ("bytes", "sha256", "git_blob_sha1")),
                    "Fixed historical route or raw identity changed")
        require(isinstance(row.get("admission"), dict) and row["admission"],
                "Missing retained provider admission locator")
        if row["encoding"] == "archive-member":
            require(row["archive_id"] in ORIGINAL_ACCEPTED_ARCHIVES and row["parts"] == [],
                    "Unselected original archive object")
            safe_member(row["member"])
            require(row["member"].endswith(".olean"),
                    "Original archive member is not a project object")
            expected_object = row["expected_object"]
            require(expected_object["module"] == name and
                    expected_object["bytes"] == old["bytes"] and
                    expected_object["sha256"] == old["sha256"] and
                    expected_object["git_blob_sha1"] == old["git_blob_sha1"] and
                    expected_object["permissions"] == old["permissions"],
                    "Archive object differs from the exact accepted identity")
            continue
        parts = row["parts"]
        require(isinstance(parts, list) and 1 <= len(parts) <= 128,
                "Missing ordered carrier parts")
        if row["encoding"] == "gzip":
            require(1 <= len(parts) <= 128, "Ordered raw gzip parts require a bounded nonempty list")
        for part in parts:
            require(isinstance(part.get("commit"), str) and
                    re.fullmatch(r"[0-9a-f]{40}", part["commit"]), "Unpinned carrier commit")
            require(isinstance(part.get("path"), str) and
                    re.fullmatch(r"[A-Za-z0-9_./-]+", part["path"]) and
                    ".." not in PurePosixPath(part["path"]).parts and
                    not PurePosixPath(part["path"]).is_absolute(), "Unsafe carrier path")
            require(isinstance(part.get("bytes"), int) and not isinstance(part["bytes"], bool) and
                    0 < part["bytes"] <= 128 * CHUNK, "Invalid encoded carrier size")
            require(re.fullmatch(r"[0-9a-f]{64}", part["sha256"]) and
                    re.fullmatch(r"[0-9a-f]{40}", part["git_blob_sha1"]), "Missing encoded carrier pins")
        require(sum(part["bytes"] for part in parts) <= 256 * CHUNK,
                "Encoded provider exceeds bounded restoration envelope")
    require(closure.get("archives") == ORIGINAL_ACCEPTED_ARCHIVES and
            sum(row["encoding"] == "archive-member" for row in carriers) == 158 and
            sum(len(row["parts"]) for row in carriers) == 191 and
            sum(expected[name]["bytes"] for name in expected) == 197409976,
            "Exact original archive, Git-part or decoded-object total changed")
    graph = closure["accepted_imports"]
    require(isinstance(graph, dict) and set(graph) == set(expected), "Accepted import graph is incomplete")
    for name, imports in graph.items():
        require(isinstance(imports, list) and len(imports) == len(set(imports)) and
                all(isinstance(dep, str) and dep in set(expected) | {"Std"} for dep in imports),
                "Unresolved accepted-provider import: " + name)
    target_map = {row["module"]: row for row in TARGETS}
    available = set(expected)
    for target in TARGETS:
        require(set(target["source_imports"]) <= available, "New target is ordered before its dependency")
        available.add(target["module"])
    visited, active = set(), set()
    def visit(name):
        if name == "Std":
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
    require(visited - set(names) == set(expected), "Provider union is not exactly the selected import closure")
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
            "schema": "p196-first-hit-fourteen-return-boundary-native-result-v1", "status": "RUNNING",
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
        self.report["charge_scope"] = "From bootstrap monotonic start to this observation; final JSON write and artifact upload excluded"
        prior = self.activation["prior_accounting"]
        self.report["prior_consumed_seconds"] = None
        self.report["all_column50_seconds"] = None
        self.report["all_column50_known_lower_bound_seconds"] = format(
            Decimal(prior["all_column50_known_lower_bound_seconds"]) +
            Decimal(self.report["current_runner_charge_ns"]) / Decimal(10**9), "f")
        atomic_json(self.evidence / "LEAN_VERIFICATION.json", self.report)

    def remaining(self):
        return self.start_ns + RUNNER_BUDGET_NS - time.monotonic_ns()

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

    def original_gate5_archive(self):
        if hasattr(self, "gate5_archive_path"):
            return self.gate5_archive_path
        spec = self.closure["archives"]["gate5"]
        self.check_authorization_deadline()
        require(self.remaining() > FINAL_RESERVE_NS + 5 * 10**9, "No archive setup time remains")
        token = os.environ.get("B3410_ACTIONS_TOKEN")
        require(isinstance(token, str) and bool(token), "Normal Actions-read token unavailable")
        destination = self.work / "original-gate5.zip"
        row = {"kind": "EXACT_ORIGINAL_GATE5_ACTIONS_ARCHIVE",
               "url": spec["archive_get_url"], "artifact_id": spec["artifact_id"],
               "destination": str(destination), "status": "INCOMPLETE",
               "started_unix_ns": time.time_ns(), "redirect_url_recorded": False,
               "authorization_forwarded": False}
        self.report["downloads"].append(row)
        begin = time.monotonic_ns()
        self.save()
        class NoRedirect(urllib.request.HTTPRedirectHandler):
            def redirect_request(self, request, response, code, message, headers, newurl):
                return None
        opener = urllib.request.build_opener(NoRedirect())
        response = None
        try:
            request = urllib.request.Request(spec["archive_get_url"], headers={
                "User-Agent": "P196-exact-original-artifact-reader",
                "Accept": "application/vnd.github+json",
                "X-GitHub-Api-Version": "2022-11-28",
                "Authorization": "Bearer " + token})
            timeout = max(1, min(60, int((self.remaining() - FINAL_RESERVE_NS) / 10**9)))
            try:
                response = opener.open(request, timeout=timeout)
            except urllib.error.HTTPError as error:
                if error.code not in (301, 302, 303, 307, 308):
                    row["http_status"] = error.code
                    error.close()
                    raise VerificationError("Original artifact API refused the exact read") from None
                location = error.headers.get("Location")
                error.close()
                require(isinstance(location, str), "Missing original artifact redirect")
                parsed = urllib.parse.urlsplit(location)
                require(parsed.scheme == "https" and parsed.username is None and parsed.password is None and
                        parsed.port in (None, 443) and isinstance(parsed.hostname, str) and
                        parsed.hostname.endswith(".blob.core.windows.net"),
                        "Unexpected original artifact storage origin")
                storage_request = urllib.request.Request(location, headers={
                    "User-Agent": "P196-exact-original-artifact-reader"})
                response = opener.open(storage_request, timeout=timeout)
                row["redirect_followed_without_credentials"] = True
            require(response is not None and response.status == 200, "Original artifact did not return bytes")
            count, digest = 0, hashlib.sha256()
            with response, destination.open("xb") as out:
                while True:
                    self.check_authorization_deadline()
                    require(self.remaining() > FINAL_RESERVE_NS, "Original archive cumulative deadline")
                    chunk = response.read(CHUNK)
                    if not chunk:
                        break
                    count += len(chunk)
                    require(count <= spec["bytes"] <= LIMITS["tooling_file_bytes"],
                            "Original archive exceeds exact declared size")
                    digest.update(chunk)
                    out.write(chunk)
                out.flush()
                os.fsync(out.fileno())
            require(count == spec["bytes"] and digest.hexdigest() == spec["sha256"],
                    "Original archive byte identity differs")
            row.update({"status": "COMPLETE", "bytes": count, "sha256": digest.hexdigest()})
            self.gate5_archive_path = destination
            return destination
        except BaseException as error:
            row["status"] = "FAILED_EXACT_ARTIFACT_TRANSPORT"
            row["failure_type"] = type(error).__name__
            raise VerificationError("Exact original artifact transport failed: " + type(error).__name__) from None
        finally:
            row["ended_unix_ns"] = time.time_ns()
            row["elapsed_ns"] = time.monotonic_ns() - begin
            self.save()


    def selected_archive(self, key):
        require(key in ("gate5", "eight", "r11_objects", "r1_initial", "r1_continuation2"), "Unselected original archive")
        if key == "gate5":
            return self.original_gate5_archive()
        if not hasattr(self, "selected_archive_paths"):
            self.selected_archive_paths = {}
        if key not in self.selected_archive_paths:
            spec = self.closure["archives"][key]
            destination = self.work / ("original-" + key + ".zip")
            raw = self.fetch_source(spec["commit"], spec["path"], destination,
                                    (spec["bytes"], spec["sha256"]))
            require(git_blob_sha1(raw) == spec["computed_archive_git_blob"],
                    "Original repository ZIP Git identity differs")
            self.selected_archive_paths[key] = destination
        return self.selected_archive_paths[key]

    def original_archive_object(self, record, expected):
        archive = self.selected_archive(record["archive_id"])
        name = record["member"]
        safe_member(name)
        self.check_authorization_deadline()
        require(self.remaining() > FINAL_RESERVE_NS, "No original archive restoration time")
        with zipfile.ZipFile(archive, "r") as handle:
            matches = [entry for entry in handle.infolist() if entry.filename == name]
            require(len(matches) == 1, "Missing or duplicate exact accepted ZIP member")
            entry = matches[0]
            require(not entry.is_dir() and not (entry.flag_bits & 1) and
                    not stat.S_ISLNK(entry.external_attr >> 16) and
                    entry.file_size == expected["bytes"] <= LIMITS["output_file_bytes"],
                    "Unsafe or incorrectly sized accepted ZIP member")
            with handle.open(entry, "r") as stream:
                raw = stream.read(expected["bytes"] + 1)
                require(len(raw) == expected["bytes"] and stream.read(1) == b"",
                        "Accepted ZIP member exceeds or misses exact object size")
        return raw

    def restore_providers(self, objects):
        cache = {}
        for record in self.closure["objects"]:
            module = record["module"]
            expected = self.expected_providers[module]
            if record["encoding"] == "archive-member":
                raw = self.original_archive_object(record, expected)
            else:
                part_paths = []
                for index, part in enumerate(record["parts"]):
                    identity = (part["bytes"], part["sha256"], part["git_blob_sha1"])
                    if identity not in cache:
                        path = self.work / "carriers" / (part["sha256"] + ".encoded")
                        raw = self.fetch_source(part["commit"], part["path"], path,
                                                (part["bytes"], part["sha256"]))
                        require(git_blob_sha1(raw) == part["git_blob_sha1"],
                                "Encoded carrier Git binding differs: " + module)
                        cache[identity] = path
                    part_paths.append(cache[identity])
                encoded = b"".join(path.read_bytes() for path in part_paths)
                if record["encoding"] == "json-zlib-base64-file":
                    encoded = decode_fixed_historical_json(record, encoded, expected)
                if record["encoding"] in ("base64", "base64-gzip"):
                    encoded = base64.b64decode(b"".join(encoded.split()), validate=True)
                if record["encoding"] in ("gzip", "base64-gzip"):
                    with gzip.GzipFile(fileobj=io.BytesIO(encoded), mode="rb") as stream:
                        raw = stream.read(expected["bytes"] + 1)
                        require(len(raw) == expected["bytes"] and stream.read(1) == b"",
                                "Decoded gzip exceeds or misses exact provider size")
                else:
                    raw = encoded
            bind_raw(raw, (expected["bytes"], expected["sha256"]), module)
            require(git_blob_sha1(raw) == expected["git_blob_sha1"],
                    "Decoded accepted object Git binding differs: " + module)
            destination = objects / module_path(module, ".olean")
            exact_write(destination, raw, expected["permissions"])
            got = bind_file(destination, (expected["bytes"], expected["sha256"]))
            require(got["permissions"] == expected["permissions"], "Restored provider mode changed")
            self.provider_paths.append(destination)
            self.report["restored_accepted_objects"].append({
                "module": module, "object_path": str(destination), **got,
                "git_blob_sha1": expected["git_blob_sha1"],
                "encoding": record["encoding"], "parts": record["parts"],
                "archive": record.get("archive_id"), "archive_member": record.get("member"),
                "admission": record["admission"], "provider_compile_or_replay": False})
            self.save()
        require(len(self.provider_paths) == 241, "Selected accepted providers did not all restore")
        atomic_json(self.evidence / "RESTORED_ACCEPTED_OBJECTS.json",
                    self.report["restored_accepted_objects"])

    def execute(self):
        commit = os.environ["GITHUB_SHA"]
        source_root = self.work / "source"
        objects = self.work / "objects"
        source_root.mkdir()
        objects.mkdir()
        for spec in TARGETS:
            for kind, suffix in (("source", ".lean"), ("audit", "Audit.lean")):
                destination = source_root / (spec["module"] + suffix)
                raw = self.fetch_source(commit, PACKET + "/source/" + destination.name + ".txt",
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
                exact_write(self.evidence / "source" / destination.name, raw)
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
                           [*strict, "-o", str(target), module + ".lean"],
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
                           [*strict, module + "Audit.lean"], source_root, env,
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
            for spec in TARGETS:
                for kind, suffix in (("source", ".lean"), ("audit", "Audit.lean")):
                    got = bind_file(self.work / "source" / (spec["module"] + suffix),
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
                    len(self.report["restored_accepted_objects"]) == 241)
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
        self.report["status"] = ("PASS_FIRST_HIT_FOURTEEN_RETURN_BOUNDARY_THREE_GATES" if len(admitted) == 1 else
                                 "FAILED_PARTIAL_" + str(len(admitted)) + "_ADMITTED")
        self.report["canonical_pool_admission"] = False
        self.report["terminal_observed_unix_ns"] = time.time_ns()
        self.save()
        return len(admitted) == 1

def validate_owner_authorization(activation, script_path):
    require("task" not in activation and "approved_task_id" not in activation,
            "Repository authority cannot accept a substituted Serotine task")
    require(os.environ.get("GITHUB_ACTOR") == "sodium-qed" and
            os.environ.get("GITHUB_ACTOR_ID") == "128518157" and
            os.environ.get("GITHUB_TRIGGERING_ACTOR") == "sodium-qed" and
            os.environ.get("GITHUB_REPOSITORY_ID") == "1417407400" and
            os.environ.get("GITHUB_WORKFLOW_SHA") == os.environ["GITHUB_SHA"] and
            os.environ.get("GITHUB_WORKFLOW_REF") == REPOSITORY +
            "/.github/workflows/p196-owner-first-hit-fourteen-return-boundary.yml@refs/heads/main" and
            os.environ.get("GITHUB_JOB") == "verify" and
            os.environ.get("GITHUB_REF") == "refs/heads/main",
            "Wrong authenticated publishing account or workflow context")
    owner = activation["owner_authorization"]
    require(isinstance(owner, dict) and owner["kind"] ==
            "AUTHENTICATED_GITHUB_WRITER_SINGLE_SOURCE_ATTEMPT" and
            owner["writer"] == {"login": "sodium-qed", "id": 128518157},
            "Missing explicit repository publishing authority")
    now = int(time.time() * 1000)
    require(type(owner["issued_at_ms"]) is int and type(owner["expires_at_ms"]) is int and
            owner["issued_at_ms"] <= now + 60000 and
            750000 <= owner["expires_at_ms"] - owner["issued_at_ms"] <= 3600000 and
            now + 750000 < owner["expires_at_ms"],
            "Authorization is stale or cannot cover the bounded runner")
    target = TARGETS[0]
    source_key = target["source_pin"][1]
    claim_path = "research/checkpoints/owner-native-verification/claims/" + source_key + ".json"
    act_path = PACKET + "/activations/" + source_key + ".json"
    require(owner["claim_path"] == claim_path and "claim_pin" not in owner,
            "Wrong canonical consumption key or circular binding")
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
    require(len(files) == 2 and {row["filename"] for row in files} == {act_path, claim_path} and
            all(row["status"] == "added" and "previous_filename" not in row for row in files),
            "Commit API must show exactly the two permitted additions")
    raw_base = "https://raw.githubusercontent.com/" + REPOSITORY + "/"
    claim_raw = fetch_authority(raw_base + head + "/" + claim_path, 65536)
    require(fetch_authority(raw_base + prep + "/" + claim_path, 65536, absent=True) is None,
            "The selected source already has a consumed attempt at preparation")
    history = unique_json(fetch_authority(api + "/commits?sha=" + head +
                                         "&path=" + claim_path + "&per_page=2", 2 * CHUNK))
    require(isinstance(history, list) and len(history) == 1 and history[0]["sha"] == head,
            "Consumption history contains an earlier attempt or deletion/recreation")
    claim = unique_json(claim_raw)
    activation_raw = (script_path.parent / "ACTIVATION.json").read_bytes()
    require(claim["activation"] == {"bytes": len(activation_raw),
                                    "sha256": sha_bytes(activation_raw),
                                    "git_blob_sha1": git_blob_sha1(activation_raw)},
            "Consumed record does not pin the complete actual ACT")
    contract = {
        "module": target["module"], "source_pin": target["source_pin"],
        "source_git_sha1": target["source_git_sha1"],
        "audit_pin": target["audit_pin"], "audit_git_sha1": target["audit_git_sha1"],
        "source_review_blob": target["source_review_blob"],
        "runner_sha256": activation["approved_runner_sha256"],
        "workflow_sha256": activation["approved_workflow_sha256"],
        "current_control_review_pin": activation["current_control_review_pin"],
        "closed_manifest_pin": activation["closed_manifest_pin"],
        "physical_custody_sha256": activation["physical_custody_sha256"],
        "standard_pins_sha256": activation["standard_pins_sha256"],
        "target_order": activation["target_order"],
        "maximum_new_targets": activation["maximum_new_targets"],
        "limits": activation["limits"],
        "runner_budget_seconds": activation["runner_budget_seconds"],
        "required_leaf_actions": target.get("required_leaf_stage_order",
                                           ["compile", "default_replay", "full_literal_audit"])
    }
    if "imported_axiom_pin" in target:
        contract["imported_axiom_pin"] = target["imported_axiom_pin"]
        contract["imported_axiom_git_sha1"] = target["imported_axiom_git_sha1"]
    require(claim["schema"] == "p196-github-owner-consumed-source-attempt-v1" and
            claim["status"] == "CONSUMED_FOR_ONE_NATIVE_ATTEMPT" and
            claim["activation_id"] == activation["activation_id"] and
            claim["preparation_commit"] == prep and claim["writer"] == owner["writer"] and
            claim["issued_at_ms"] == owner["issued_at_ms"] and
            claim["expires_at_ms"] == owner["expires_at_ms"] and claim["contract"] == contract,
            "Consumed record does not bind this exact reviewed proof attempt")
    require(claim["serotine_identity_or_fence_claimed"] is False and
            claim["existing_serotine_workflows_modified"] is False and
            claim["bootstrap_failure_refunds_attempt"] is False,
            "Repository authority cannot impersonate Serotine or refund an attempt")
    require(activation["legacy_preflight"]["same_source_active_runs"] == [] and
            activation["legacy_preflight"]["same_source_admission_observed"] is False,
            "Missing explicit legacy-route exclusion")
    exact_write(script_path.parent / "OWNER_AUTHORITY.json",
                (json.dumps({"status": "PASS_ACTUAL_OWNER_PUSH_AND_DURABLE_NEW_CLAIM",
                             "actual_head": head, "preparation": prep,
                             "event_bytes": len(event_raw), "event_sha256": sha_bytes(event_raw),
                             "claim": claim, "claim_bytes": len(claim_raw),
                             "claim_sha256": sha_bytes(claim_raw),
                             "requests": requests, "checked_unix_ns": time.time_ns()},
                            indent=2) + "\n").encode())

def validate_activation(activation, script_path):
    require(activation["enabled"] is True and activation["status"] ==
            "OWNER_APPROVED_FIRST_HIT_FOURTEEN_RETURN_BOUNDARY_THREE_GATES", "Activation is disabled")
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
            activation["maximum_new_targets"] == 1, "Broadened native scope")
    require(activation["physical_custody_sha256"] == PHYSICAL_CUSTODY[1] and
            activation["standard_pins_sha256"] == STANDARD_PINS[1],
            "Wrong accepted-provider or runtime pins")
    require(activation["limits"] == LIMITS and activation["runner_budget_seconds"] == 750,
            "Resource envelope differs from approved proposal")
    require(activation["provider_restoration"] == {
        "mode": "EXACT_ACCEPTED_OBJECT_BYTES_ONLY", "accepted_modules": 241,
        "provider_compile_count": 0, "provider_replay_count": 0,
        "new_provider_mathematical_credit": 0}, "Provider rebuilding or replay was requested")
    for key in ("closed_manifest_pin", "current_control_review_pin"):
        pin = activation[key]
        require(isinstance(pin, list) and len(pin) == 2 and
                isinstance(pin[0], int) and not isinstance(pin[0], bool) and 0 < pin[0] <= 2 * CHUNK and
                isinstance(pin[1], str) and re.fullmatch(r"[0-9a-f]{64}", pin[1]),
                "Missing complete current closure or control-review binding")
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
        custody_raw = (evidence / "control/ACCEPTED_OBJECT_IDENTITIES_257.json").read_bytes()
        review_raw = (evidence / "control/CURRENT_CONTROL_REVIEW.json").read_bytes()
        bind_raw(closure_raw, tuple(activation["closed_manifest_pin"]), "Closed accepted-object manifest")
        bind_raw(custody_raw, PHYSICAL_CUSTODY, "Pinned original61 identities plus actual admitted OneEightLow111FiveFifteenEndpointExclusionsCore custody")
        require(git_blob_sha1(custody_raw) == PHYSICAL_CUSTODY_GIT, "Physical custody Git pin changed")
        bind_raw(review_raw, tuple(activation["current_control_review_pin"]), "Current genuine control review")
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
