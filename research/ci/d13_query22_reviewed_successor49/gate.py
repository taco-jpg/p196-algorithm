#!/usr/bin/env python3
"""Exactly49 frozen reviewed sources;403 hosted and two qualified local pairs remain copy-only."""
from pathlib import Path, PurePosixPath
import datetime, hashlib, json, os, re, resource, signal, stat, subprocess, sys, time, traceback, zipfile
import urllib.request, urllib.error, urllib.parse
import runpy
REPO = Path.cwd().resolve()
DIR = REPO / 'research/ci/d13_query22_reviewed_successor49'
CONTEXT_SHA = 'd670df52fdea9de399afc9c43c844dc96e2cefaf0c5343998fe14f67ead46ed8'
COMPILER_SHA = '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
CHECKER_SHA = '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
CHECKER_COMMIT = 'e11f65c651edd58d68ba260015d2bfde5102cd7f'
PUBLICATION_HELPER_SHA = '834b49d75db99b2f8d6af0c42c5dc0e4aef1df73c46a9d8f1c9c31d0ad324ff0'
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
LOCAL_LEAF_MODULES = frozenset(["Query22C0HighPairScalar", "Query22C0HighPairEleventhScalar"])
TARGET_SOURCE_PINS = {
  "P196.UniformSixRelaxationProbe.Query22C0OneOneNineExcluded": "6ea179460f9eb3367e2bbdd05dde2e3fd493dc8efe2b3341659ee64f5ff1a13f",
  "P196.UniformSixRelaxationProbe.Query22C0ThirteenSuccessor": "9d6686d5754a7f7e1b65b4cccf7384dd2a7961ef458ab54e04e05eb0db794909",
  "P196.UniformSixRelaxationProbe.Query22C0GenericDepthTwelvePrefix": "2e0ae61ebed34da4d6e844756a853db39693c06955a084db6db80a2cdc785973",
  "P196.UniformSixRelaxationProbe.Query22C0LowModeSeventeenOneSuccessor": "caa8aef27acbf4464786a83aebe52c2545412c64ea3e30d8492cf3d697601e80",
  "P196.UniformSixRelaxationProbe.Query22C0SeventeenOneDepthTwelve": "5914ba1eeacb2744b42c90778999dfe8b5195d2e84db46a920a053b2a4328ee5",
  "P196.UniformSixRelaxationProbe.Query22C0SeventeenOneLateTailProfile": "9df8bdbbd25a9a70eee403db9879d3801813a2cf055264b676778ed3dcb6dcd8",
  "P196.UniformSixRelaxationProbe.Query22C0LateSevenPost20Exclusion": "82981bf4005216f1dbdeb8a68d76e25afe66fb55a1081256d5086175dd9a1c85",
  "P196.UniformSixRelaxationProbe.Query22C0GenericFifteenObstruction": "cf2194a3fdff32118fb379778e56442c743460f558fc66df662d6da795b52a74",
  "P196.UniformSixRelaxationProbe.Query22C0FourteenFifteenDepthTwelve": "86a91f9ad30455b321c4c817493ed82be5c5bea577aba39b9b966325ac7ed3de",
  "P196.UniformSixRelaxationProbe.Query22C0FourteenMiddleSeam": "2fa23884082be5104821c99589c898852e48355dc9020ff94f4e279b91229b71",
  "P196.UniformSixRelaxationProbe.Query22C0FourteenThirdLapProfile": "af0ae9c5f83df440c3838674bce7981f01408cda976b4d3e63d521755590b38a",
  "P196.UniformSixRelaxationProbe.Query22C0FourteenBackwardPorts": "a6fad695b9d837b81d4db8bcfb0ccd6843e4553ff6784524806837e4b64b103a",
  "P196.UniformSixRelaxationProbe.Query22C0FourteenFirstBitZero": "ea46ecdb99a3f0e014c9946a26b500651d10c8e25788beccc6a7d9022167b92b",
  "P196.UniformSixRelaxationProbe.Query22C0FourteenTemporalSelection": "1fe37974fec337619f34979c6216cdd6901f84c55d3cf27cb3653eb74c3d1653",
  "P196.UniformSixRelaxationProbe.Query22PartialProfileTerminalSixthPorts": "fcf57099702c3fec0c173f60cda5873c4d4fe80f163d978d3b5cd1be215883ef",
  "P196.UniformSixRelaxationProbe.Query22C0FourteenNinthTail": "bd9d34524a98708851d2bffc00e7e3085c8b950b8df2dcf982ba3f1d29eda279",
  "P196.UniformSixRelaxationProbe.Query22C0FourteenTerminalPorts": "67948255652fc3be730227a8a8a69de0c43af5241fb1e1bc1117130f80dfa542",
  "P196.UniformSixRelaxationProbe.Query22NinthReturnArithmetic": "8576ad5e9798f23c37ef387b63f0311a1b456e9a73cb672ddd5ed91701e13c21",
  "P196.UniformSixRelaxationProbe.Query22C0FourteenNinthReturn": "6e2b71e0dd601f89e9c0492b8ac8b735a30fc4b0d6886af0c06ef30a282329ac",
  "P196.UniformSixRelaxationProbe.Query22C0FourteenTwelveReturnExcluded": "613cb37bcb1c8800c913aa7c2b4647915513ea90a2dfe35a39475c1a53b601c8",
  "P196.UniformSixRelaxationProbe.Query22C0NinePlateauNextBound": "7639a431a97137d21a6966bf0ad6f16cb3958f0d265f00e5646cdc2b12ec7144",
  "P196.UniformSixRelaxationProbe.Query22C0GenericSeventeenPrefix": "dacefdbc9e28f25093b8ccfdfc003cfcd6fe7fd02ca4ef5be744a0f65a5f81ba",
  "P196.UniformSixRelaxationProbe.Query22C0GenericSeventeenOneProfile": "7f5dc2421ad84f089964d190a12f0ca43462873a859948da56c62e8b7857c6a9",
  "P196.UniformSixRelaxationProbe.Query22C0GenericSeventeenZeroExcluded": "f6f09fd56326b41ce9e71e640a003e7afd4fccdd90b7659bb29bc018aac0c50a",
  "P196.UniformSixRelaxationProbe.Query22C0GenericSeventeenObstruction": "0e4a7ad2cc6587482ec2cc9ee95a581a6145b4a1635d3d4fcedfba13b3eaadb8",
  "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenMiddleSeam": "4b94e2a162f6190bab9c0db59e32995a4052608d0697f2625ceac4743afbf60d",
  "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenThirdLapProfile": "8c304e2c13d0f34dc6d7640b0be07b36f3f230c47a0e188055a37907707b6033",
  "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenBackwardPorts": "2ecef550c96540c44d173e7a43c80b31e8cde641e331c457cada25c19c643aac",
  "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenFirstBitZero": "f38850104f5ca6b8dd77b015fffaa0d0fe3d0f1ad606357b0c79491c7f978227",
  "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenTemporalSelection": "da57d610148e5cde5463368b2904eb622383ad50c48666b3a36122d0a6006a6e",
  "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenNinthTail": "d7e3763644fc78c549f08b07ace78c03ff3804af0638cd1b95b215f5cd46d3cf",
  "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenTerminalPorts": "9c2ac815d86d731daaad99c12563ac340ceaaf8944e01c14d85bbec7412458b2",
  "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenNinthReturn": "81c74b9f3b96cb395bd4359a9c75f7cd81d539e03c926dbb0db7d37d74ce9670",
  "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenTwelveReturnExcluded": "53ee9420727403eb9b1d1f6905cd477769a187203b5ae131eba691828937d330",
  "P196.UniformSixRelaxationProbe.Query22C0ThirteenZeroLateBridge": "317d9013d17cf0b5cbae5db8da6b2e95b2127f95e8cf788ea3e40301173163b0",
  "P196.UniformSixRelaxationProbe.Query22C0ThirteenOneLateBridge": "cf1f96c91c814839e4f2aaa9a8ad1f0597d0afe349af0bed79013ad1d23bd717",
  "P196.UniformSixRelaxationProbe.Query22C0ThirteenOneExcluded": "0b9a569bf048a9d5423747ebb3c1da7a40315f014514b0ace5af0f38a270a7b8",
  "P196.UniformSixRelaxationProbe.Query22C0ThirteenZeroEarly": "292b9b1232ed472f2b00689f963c77630e6bb0f8e36ff239686140e6f888a13f",
  "P196.UniformSixRelaxationProbe.Query22LateSevenTerminalPorts": "25023cb22a8a84b2a96cc9cff4f4adcbf238023666c2318d59fb679c749235f9",
  "P196.UniformSixRelaxationProbe.Query22C0ThirteenZeroReturn": "964f83fcf3ae6eafbdeaba685f5a0166c35618315fdf50f125947d4bf12bc87f",
  "P196.UniformSixRelaxationProbe.Query22C0ThirteenZeroNinePlateau": "43213207030a42c56e01d7a3847751dfc6527a34ea059c4e6122c51aeba67f0c",
  "P196.UniformSixRelaxationProbe.Query22C0ThirteenExcluded": "dff582ff8e8c4ad0739659367a0023d5ba5fc934ae12748eb53761efb59bb34e",
  "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenThirteenReturn": "8399369fc22aa88c9ce5de90315756f41ca4f02a4e8cb5a7943e6d8ce7db7f73",
  "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenReturnFourteenPorts": "b48fd1c62bb7ac36f09921851a7e373b25603a76061bb132c70a33b4cf978278",
  "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenRowTwentyFour": "15ed2705dedafe0dfc654f950dce71f5630c895507a69eed5f54e80c62c40c32",
  "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenPositiveNinthBackward": "2fc2089128f8ba5c27ed72e989e3f18e56cdcfba82b121bc33fa4c347b7904d0",
  "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenReturnFourteenBackward": "917257f8d12f2b4256e54edf49b3aa6f3418ca0a321f3f3c057306c3904967ba",
  "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenFirstNinthCarry": "eab3b4fb345a2525958be2c35decdd53edfb0d6b261b624665bc5d659405ac5d",
  "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenZeroSecondCarry": "a87e93575b1501de324b7fa2dd17149146d575d8d41971cf64ef9ed0659985c8"
}
TARGET_ENDPOINTS = {
  "P196.UniformSixRelaxationProbe.Query22C0OneOneNineExcluded": [
    "UniformSixRelaxationProbe.Query22C0OneOneNineExcluded.one_one_nine_excluded_core",
    "UniformSixRelaxationProbe.Query22C0OneOneNineExcluded.observed_one_first_refinement",
    "UniformSixRelaxationProbe.Query22C0OneOneNineExcluded.first228_one_first_refinement",
    "UniformSixRelaxationProbe.Query22C0OneOneNineExcluded.first228_one_first_twelve_excluded"
  ],
  "P196.UniformSixRelaxationProbe.Query22C0ThirteenSuccessor": [
    "UniformSixRelaxationProbe.Query22C0ThirteenSuccessor.thirteen_anchors_core",
    "UniformSixRelaxationProbe.Query22C0ThirteenSuccessor.observed_thirteen_profile",
    "UniformSixRelaxationProbe.Query22C0ThirteenSuccessor.first228_thirteen_profile"
  ],
  "P196.UniformSixRelaxationProbe.Query22C0GenericDepthTwelvePrefix": [
    "UniformSixRelaxationProbe.Query22C0GenericDepthTwelvePrefix.row_twelve_prefix_core"
  ],
  "P196.UniformSixRelaxationProbe.Query22C0LowModeSeventeenOneSuccessor": [
    "UniformSixRelaxationProbe.Query22C0LowModeSeventeenOneSuccessor.low_mode_seventeen_one_successor_core",
    "UniformSixRelaxationProbe.Query22C0LowModeSeventeenOneSuccessor.retained_low_mode_seventeen_one_profile",
    "UniformSixRelaxationProbe.Query22C0LowModeSeventeenOneSuccessor.observed_low_mode_seventeen_one_profile"
  ],
  "P196.UniformSixRelaxationProbe.Query22C0SeventeenOneDepthTwelve": [
    "UniformSixRelaxationProbe.Query22C0SeventeenOneDepthTwelve.depth_twelve_seam_selection",
    "UniformSixRelaxationProbe.Query22C0SeventeenOneDepthTwelve.eleven_tail_contradiction",
    "UniformSixRelaxationProbe.Query22C0SeventeenOneDepthTwelve.two_tail_profile",
    "UniformSixRelaxationProbe.Query22C0SeventeenOneDepthTwelve.first228_m17_two_tails"
  ],
  "P196.UniformSixRelaxationProbe.Query22C0SeventeenOneLateTailProfile": [
    "UniformSixRelaxationProbe.Query22C0SeventeenOneLateTailProfile.shifted_early_profile",
    "UniformSixRelaxationProbe.Query22C0SeventeenOneLateTailProfile.late_rows_core",
    "UniformSixRelaxationProbe.Query22C0SeventeenOneLateTailProfile.late_tail_profile_core",
    "UniformSixRelaxationProbe.Query22C0SeventeenOneLateTailProfile.observed_late_tail_profile"
  ],
  "P196.UniformSixRelaxationProbe.Query22C0LateSevenPost20Exclusion": [
    "UniformSixRelaxationProbe.Query22C0LateSevenPost20Exclusion.late_seven_nine_corner_excluded"
  ],
  "P196.UniformSixRelaxationProbe.Query22C0GenericFifteenObstruction": [
    "UniformSixRelaxationProbe.Query22C0GenericFifteenObstruction.one_one_fifteen_excluded_core",
    "UniformSixRelaxationProbe.Query22C0GenericFifteenObstruction.first228_one_first_fifteen_excluded"
  ],
  "P196.UniformSixRelaxationProbe.Query22C0FourteenFifteenDepthTwelve": [
    "UniformSixRelaxationProbe.Query22C0FourteenFifteenDepthTwelve.zero_residue_depth_twelve_core",
    "UniformSixRelaxationProbe.Query22C0FourteenFifteenDepthTwelve.fourteen_depth_twelve_core",
    "UniformSixRelaxationProbe.Query22C0FourteenFifteenDepthTwelve.fifteen_depth_twelve_core",
    "UniformSixRelaxationProbe.Query22C0FourteenFifteenDepthTwelve.first228_fourteen_fifteen_depth_twelve"
  ],
  "P196.UniformSixRelaxationProbe.Query22C0FourteenMiddleSeam": [
    "UniformSixRelaxationProbe.Query22C0FourteenMiddleSeam.fourteen_temporal_core",
    "UniformSixRelaxationProbe.Query22C0FourteenMiddleSeam.fourteen_middle_seam_core",
    "UniformSixRelaxationProbe.Query22C0FourteenMiddleSeam.first228_m14_middle_seam"
  ],
  "P196.UniformSixRelaxationProbe.Query22C0FourteenThirdLapProfile": [
    "UniformSixRelaxationProbe.Query22C0FourteenThirdLapProfile.fourteen_third_lap_core",
    "UniformSixRelaxationProbe.Query22C0FourteenThirdLapProfile.first228_m14_third_lap_profile",
    "UniformSixRelaxationProbe.Query22C0FourteenThirdLapProfile.partial_profile_sixth_port_core"
  ],
  "P196.UniformSixRelaxationProbe.Query22C0FourteenBackwardPorts": [
    "UniformSixRelaxationProbe.Query22C0FourteenBackwardPorts.fourteen_backward_ports_core",
    "UniformSixRelaxationProbe.Query22C0FourteenBackwardPorts.first228_m14_backward_ports"
  ],
  "P196.UniformSixRelaxationProbe.Query22C0FourteenFirstBitZero": [
    "UniformSixRelaxationProbe.Query22C0FourteenFirstBitZero.fourteen_first_bit_zero_core",
    "UniformSixRelaxationProbe.Query22C0FourteenFirstBitZero.first228_m14_first_bit_zero"
  ],
  "P196.UniformSixRelaxationProbe.Query22C0FourteenTemporalSelection": [
    "UniformSixRelaxationProbe.Query22C0FourteenTemporalSelection.fourteen_temporal_selection_core",
    "UniformSixRelaxationProbe.Query22C0FourteenTemporalSelection.first228_m14_temporal_selection"
  ],
  "P196.UniformSixRelaxationProbe.Query22PartialProfileTerminalSixthPorts": [
    "UniformSixRelaxationProbe.Query22PartialProfileTerminalSixthPorts.partial_profile_terminal_sixth_ports"
  ],
  "P196.UniformSixRelaxationProbe.Query22C0FourteenNinthTail": [
    "UniformSixRelaxationProbe.Query22C0FourteenNinthTail.fourteen_ninth_tail_core",
    "UniformSixRelaxationProbe.Query22C0FourteenNinthTail.first228_m14_ninth_tail"
  ],
  "P196.UniformSixRelaxationProbe.Query22C0FourteenTerminalPorts": [
    "UniformSixRelaxationProbe.Query22C0FourteenTerminalPorts.fourteen_terminal_ports_core",
    "UniformSixRelaxationProbe.Query22C0FourteenTerminalPorts.first228_m14_terminal_ports"
  ],
  "P196.UniformSixRelaxationProbe.Query22NinthReturnArithmetic": [
    "UniformSixRelaxationProbe.Query22NinthReturnArithmetic.row26_ninth",
    "UniformSixRelaxationProbe.Query22NinthReturnArithmetic.row25_ninth",
    "UniformSixRelaxationProbe.Query22NinthReturnArithmetic.eighth_funnel"
  ],
  "P196.UniformSixRelaxationProbe.Query22C0FourteenNinthReturn": [
    "UniformSixRelaxationProbe.Query22C0FourteenNinthReturn.fourteen_ninth_return_core",
    "UniformSixRelaxationProbe.Query22C0FourteenNinthReturn.first228_m14_ninth_return"
  ],
  "P196.UniformSixRelaxationProbe.Query22C0FourteenTwelveReturnExcluded": [
    "UniformSixRelaxationProbe.Query22C0FourteenTwelveReturnExcluded.first228_m14_twelve_return_excluded"
  ],
  "P196.UniformSixRelaxationProbe.Query22C0NinePlateauNextBound": [
    "UniformSixRelaxationProbe.Query22C0NinePlateauNextBound.nine_plateau_next_bound"
  ],
  "P196.UniformSixRelaxationProbe.Query22C0GenericSeventeenPrefix": [
    "UniformSixRelaxationProbe.Query22C0GenericSeventeenPrefix.seventeen_base_core",
    "UniformSixRelaxationProbe.Query22C0GenericSeventeenPrefix.seventeen_prefix_core"
  ],
  "P196.UniformSixRelaxationProbe.Query22C0GenericSeventeenOneProfile": [
    "UniformSixRelaxationProbe.Query22C0GenericSeventeenOneProfile.seventeen_one_successor_core",
    "UniformSixRelaxationProbe.Query22C0GenericSeventeenOneProfile.seventeen_two_tail_core"
  ],
  "P196.UniformSixRelaxationProbe.Query22C0GenericSeventeenZeroExcluded": [
    "UniformSixRelaxationProbe.Query22C0GenericSeventeenZeroExcluded.seventeen_zero_excluded_core",
    "UniformSixRelaxationProbe.Query22C0GenericSeventeenZeroExcluded.first228_seventeen_zero_excluded",
    "UniformSixRelaxationProbe.Query22C0GenericSeventeenZeroExcluded.first228_seventeen_fifteenth_one"
  ],
  "P196.UniformSixRelaxationProbe.Query22C0GenericSeventeenObstruction": [
    "UniformSixRelaxationProbe.Query22C0GenericSeventeenObstruction.seventeen_one_excluded_core",
    "UniformSixRelaxationProbe.Query22C0GenericSeventeenObstruction.first228_one_first_seventeen_excluded"
  ],
  "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenMiddleSeam": [
    "UniformSixRelaxationProbe.Query22C0GenericFourteenMiddleSeam.one_one_fourteen_middle_core",
    "UniformSixRelaxationProbe.Query22C0GenericFourteenMiddleSeam.first228_one_first_fourteen_middle"
  ],
  "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenThirdLapProfile": [
    "UniformSixRelaxationProbe.Query22C0GenericFourteenThirdLapProfile.fourteen_third_lap_core"
  ],
  "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenBackwardPorts": [
    "UniformSixRelaxationProbe.Query22C0GenericFourteenBackwardPorts.fourteen_backward_ports_core"
  ],
  "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenFirstBitZero": [
    "UniformSixRelaxationProbe.Query22C0GenericFourteenFirstBitZero.fourteen_first_bit_zero_core"
  ],
  "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenTemporalSelection": [
    "UniformSixRelaxationProbe.Query22C0GenericFourteenTemporalSelection.fourteen_temporal_selection_core"
  ],
  "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenNinthTail": [
    "UniformSixRelaxationProbe.Query22C0GenericFourteenNinthTail.fourteen_ninth_tail_core"
  ],
  "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenTerminalPorts": [
    "UniformSixRelaxationProbe.Query22C0GenericFourteenTerminalPorts.fourteen_terminal_ports_core"
  ],
  "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenNinthReturn": [
    "UniformSixRelaxationProbe.Query22C0GenericFourteenNinthReturn.fourteen_ninth_return_core",
    "UniformSixRelaxationProbe.Query22C0GenericFourteenNinthReturn.generic_fourteen_ninth_return_core",
    "UniformSixRelaxationProbe.Query22C0GenericFourteenNinthReturn.first228_one_first_fourteen_ninth_return"
  ],
  "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenTwelveReturnExcluded": [
    "UniformSixRelaxationProbe.Query22C0GenericFourteenTwelveReturnExcluded.first228_one_first_fourteen_four_return"
  ],
  "P196.UniformSixRelaxationProbe.Query22C0ThirteenZeroLateBridge": [
    "UniformSixRelaxationProbe.Query22C0ThirteenZeroLateBridge.thirteen_zero_late_core",
    "UniformSixRelaxationProbe.Query22C0ThirteenZeroLateBridge.observed_thirteen_zero_late",
    "UniformSixRelaxationProbe.Query22C0ThirteenZeroLateBridge.first228_thirteen_zero_late"
  ],
  "P196.UniformSixRelaxationProbe.Query22C0ThirteenOneLateBridge": [
    "UniformSixRelaxationProbe.Query22C0ThirteenOneLateBridge.thirteen_one_late_core",
    "UniformSixRelaxationProbe.Query22C0ThirteenOneLateBridge.first228_thirteen_late_profile"
  ],
  "P196.UniformSixRelaxationProbe.Query22C0ThirteenOneExcluded": [
    "UniformSixRelaxationProbe.Query22C0ThirteenOneExcluded.thirteen_one_excluded_core",
    "UniformSixRelaxationProbe.Query22C0ThirteenOneExcluded.first228_thirteen_zero_selection"
  ],
  "P196.UniformSixRelaxationProbe.Query22C0ThirteenZeroEarly": [
    "UniformSixRelaxationProbe.Query22C0ThirteenZeroEarly.thirteen_zero_early_core"
  ],
  "P196.UniformSixRelaxationProbe.Query22LateSevenTerminalPorts": [
    "UniformSixRelaxationProbe.Query22LateSevenTerminalPorts.late_seven_terminal_ports"
  ],
  "P196.UniformSixRelaxationProbe.Query22C0ThirteenZeroReturn": [
    "UniformSixRelaxationProbe.Query22C0ThirteenZeroReturn.thirteen_zero_return_core"
  ],
  "P196.UniformSixRelaxationProbe.Query22C0ThirteenZeroNinePlateau": [
    "UniformSixRelaxationProbe.Query22C0ThirteenZeroNinePlateau.thirteen_zero_nine_plateau_core"
  ],
  "P196.UniformSixRelaxationProbe.Query22C0ThirteenExcluded": [
    "UniformSixRelaxationProbe.Query22C0ThirteenExcluded.thirteen_zero_excluded_core",
    "UniformSixRelaxationProbe.Query22C0ThirteenExcluded.first228_thirteen_excluded"
  ],
  "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenThirteenReturn": [
    "UniformSixRelaxationProbe.Query22C0GenericFourteenThirteenReturn.fourteen_thirteen_return_core",
    "UniformSixRelaxationProbe.Query22C0GenericFourteenThirteenReturn.first228_one_first_fourteen_thirteen_return"
  ],
  "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenReturnFourteenPorts": [
    "UniformSixRelaxationProbe.Query22C0GenericFourteenReturnFourteenPorts.fourteen_return_fourteen_ports_core"
  ],
  "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenRowTwentyFour": [
    "UniformSixRelaxationProbe.Query22C0GenericFourteenRowTwentyFour.fourteen_row_twenty_four_core"
  ],
  "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenPositiveNinthBackward": [
    "UniformSixRelaxationProbe.Query22C0GenericFourteenPositiveNinthBackward.fourteen_positive_ninth_backward_core"
  ],
  "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenReturnFourteenBackward": [
    "UniformSixRelaxationProbe.Query22C0GenericFourteenReturnFourteenBackward.fourteen_return_fourteen_backward_core"
  ],
  "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenFirstNinthCarry": [
    "UniformSixRelaxationProbe.Query22C0GenericFourteenFirstNinthCarry.fourteen_first_ninth_carry_one"
  ],
  "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenZeroSecondCarry": [
    "UniformSixRelaxationProbe.Query22C0GenericFourteenZeroSecondCarry.fourteen_zero_second_carry_core"
  ]
}
TARGET_AUDIT_NAMESPACES = {
  "P196.UniformSixRelaxationProbe.Query22C0OneOneNineExcluded": "UniformSixRelaxationProbe.Query22C0OneOneNineExcluded",
  "P196.UniformSixRelaxationProbe.Query22C0ThirteenSuccessor": "UniformSixRelaxationProbe.Query22C0ThirteenSuccessor",
  "P196.UniformSixRelaxationProbe.Query22C0GenericDepthTwelvePrefix": "UniformSixRelaxationProbe.Query22C0GenericDepthTwelvePrefix",
  "P196.UniformSixRelaxationProbe.Query22C0LowModeSeventeenOneSuccessor": "UniformSixRelaxationProbe.Query22C0LowModeSeventeenOneSuccessor",
  "P196.UniformSixRelaxationProbe.Query22C0SeventeenOneDepthTwelve": "UniformSixRelaxationProbe.Query22C0SeventeenOneDepthTwelve",
  "P196.UniformSixRelaxationProbe.Query22C0SeventeenOneLateTailProfile": "UniformSixRelaxationProbe.Query22C0SeventeenOneLateTailProfile",
  "P196.UniformSixRelaxationProbe.Query22C0LateSevenPost20Exclusion": "UniformSixRelaxationProbe.Query22C0LateSevenPost20Exclusion",
  "P196.UniformSixRelaxationProbe.Query22C0GenericFifteenObstruction": "UniformSixRelaxationProbe.Query22C0GenericFifteenObstruction",
  "P196.UniformSixRelaxationProbe.Query22C0FourteenFifteenDepthTwelve": "UniformSixRelaxationProbe.Query22C0FourteenFifteenDepthTwelve",
  "P196.UniformSixRelaxationProbe.Query22C0FourteenMiddleSeam": "UniformSixRelaxationProbe.Query22C0FourteenMiddleSeam",
  "P196.UniformSixRelaxationProbe.Query22C0FourteenThirdLapProfile": "UniformSixRelaxationProbe.Query22C0FourteenThirdLapProfile",
  "P196.UniformSixRelaxationProbe.Query22C0FourteenBackwardPorts": "UniformSixRelaxationProbe.Query22C0FourteenBackwardPorts",
  "P196.UniformSixRelaxationProbe.Query22C0FourteenFirstBitZero": "UniformSixRelaxationProbe.Query22C0FourteenFirstBitZero",
  "P196.UniformSixRelaxationProbe.Query22C0FourteenTemporalSelection": "UniformSixRelaxationProbe.Query22C0FourteenTemporalSelection",
  "P196.UniformSixRelaxationProbe.Query22PartialProfileTerminalSixthPorts": "UniformSixRelaxationProbe.Query22PartialProfileTerminalSixthPorts",
  "P196.UniformSixRelaxationProbe.Query22C0FourteenNinthTail": "UniformSixRelaxationProbe.Query22C0FourteenNinthTail",
  "P196.UniformSixRelaxationProbe.Query22C0FourteenTerminalPorts": "UniformSixRelaxationProbe.Query22C0FourteenTerminalPorts",
  "P196.UniformSixRelaxationProbe.Query22NinthReturnArithmetic": "UniformSixRelaxationProbe.Query22NinthReturnArithmetic",
  "P196.UniformSixRelaxationProbe.Query22C0FourteenNinthReturn": "UniformSixRelaxationProbe.Query22C0FourteenNinthReturn",
  "P196.UniformSixRelaxationProbe.Query22C0FourteenTwelveReturnExcluded": "UniformSixRelaxationProbe.Query22C0FourteenTwelveReturnExcluded",
  "P196.UniformSixRelaxationProbe.Query22C0NinePlateauNextBound": "UniformSixRelaxationProbe.Query22C0NinePlateauNextBound",
  "P196.UniformSixRelaxationProbe.Query22C0GenericSeventeenPrefix": "UniformSixRelaxationProbe.Query22C0GenericSeventeenPrefix",
  "P196.UniformSixRelaxationProbe.Query22C0GenericSeventeenOneProfile": "UniformSixRelaxationProbe.Query22C0GenericSeventeenOneProfile",
  "P196.UniformSixRelaxationProbe.Query22C0GenericSeventeenZeroExcluded": "UniformSixRelaxationProbe.Query22C0GenericSeventeenZeroExcluded",
  "P196.UniformSixRelaxationProbe.Query22C0GenericSeventeenObstruction": "UniformSixRelaxationProbe.Query22C0GenericSeventeenObstruction",
  "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenMiddleSeam": "UniformSixRelaxationProbe.Query22C0GenericFourteenMiddleSeam",
  "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenThirdLapProfile": "UniformSixRelaxationProbe.Query22C0GenericFourteenThirdLapProfile",
  "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenBackwardPorts": "UniformSixRelaxationProbe.Query22C0GenericFourteenBackwardPorts",
  "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenFirstBitZero": "UniformSixRelaxationProbe.Query22C0GenericFourteenFirstBitZero",
  "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenTemporalSelection": "UniformSixRelaxationProbe.Query22C0GenericFourteenTemporalSelection",
  "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenNinthTail": "UniformSixRelaxationProbe.Query22C0GenericFourteenNinthTail",
  "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenTerminalPorts": "UniformSixRelaxationProbe.Query22C0GenericFourteenTerminalPorts",
  "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenNinthReturn": "UniformSixRelaxationProbe.Query22C0GenericFourteenNinthReturn",
  "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenTwelveReturnExcluded": "UniformSixRelaxationProbe.Query22C0GenericFourteenTwelveReturnExcluded",
  "P196.UniformSixRelaxationProbe.Query22C0ThirteenZeroLateBridge": "UniformSixRelaxationProbe.Query22C0ThirteenZeroLateBridge",
  "P196.UniformSixRelaxationProbe.Query22C0ThirteenOneLateBridge": "UniformSixRelaxationProbe.Query22C0ThirteenOneLateBridge",
  "P196.UniformSixRelaxationProbe.Query22C0ThirteenOneExcluded": "UniformSixRelaxationProbe.Query22C0ThirteenOneExcluded",
  "P196.UniformSixRelaxationProbe.Query22C0ThirteenZeroEarly": "UniformSixRelaxationProbe.Query22C0ThirteenZeroEarly",
  "P196.UniformSixRelaxationProbe.Query22LateSevenTerminalPorts": "UniformSixRelaxationProbe.Query22LateSevenTerminalPorts",
  "P196.UniformSixRelaxationProbe.Query22C0ThirteenZeroReturn": "UniformSixRelaxationProbe.Query22C0ThirteenZeroReturn",
  "P196.UniformSixRelaxationProbe.Query22C0ThirteenZeroNinePlateau": "UniformSixRelaxationProbe.Query22C0ThirteenZeroNinePlateau",
  "P196.UniformSixRelaxationProbe.Query22C0ThirteenExcluded": "UniformSixRelaxationProbe.Query22C0ThirteenExcluded",
  "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenThirteenReturn": "UniformSixRelaxationProbe.Query22C0GenericFourteenThirteenReturn",
  "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenReturnFourteenPorts": "UniformSixRelaxationProbe.Query22C0GenericFourteenReturnFourteenPorts",
  "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenRowTwentyFour": "UniformSixRelaxationProbe.Query22C0GenericFourteenRowTwentyFour",
  "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenPositiveNinthBackward": "UniformSixRelaxationProbe.Query22C0GenericFourteenPositiveNinthBackward",
  "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenReturnFourteenBackward": "UniformSixRelaxationProbe.Query22C0GenericFourteenReturnFourteenBackward",
  "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenFirstNinthCarry": "UniformSixRelaxationProbe.Query22C0GenericFourteenFirstNinthCarry",
  "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenZeroSecondCarry": "UniformSixRelaxationProbe.Query22C0GenericFourteenZeroSecondCarry"
}
LANE_TARGETS = {
  "chain": [
    "P196.UniformSixRelaxationProbe.Query22C0OneOneNineExcluded",
    "P196.UniformSixRelaxationProbe.Query22C0ThirteenSuccessor",
    "P196.UniformSixRelaxationProbe.Query22C0GenericDepthTwelvePrefix",
    "P196.UniformSixRelaxationProbe.Query22C0LowModeSeventeenOneSuccessor",
    "P196.UniformSixRelaxationProbe.Query22C0SeventeenOneDepthTwelve",
    "P196.UniformSixRelaxationProbe.Query22C0SeventeenOneLateTailProfile",
    "P196.UniformSixRelaxationProbe.Query22C0LateSevenPost20Exclusion",
    "P196.UniformSixRelaxationProbe.Query22C0GenericFifteenObstruction",
    "P196.UniformSixRelaxationProbe.Query22C0FourteenFifteenDepthTwelve",
    "P196.UniformSixRelaxationProbe.Query22C0FourteenMiddleSeam",
    "P196.UniformSixRelaxationProbe.Query22C0FourteenThirdLapProfile",
    "P196.UniformSixRelaxationProbe.Query22C0FourteenBackwardPorts",
    "P196.UniformSixRelaxationProbe.Query22C0FourteenFirstBitZero",
    "P196.UniformSixRelaxationProbe.Query22C0FourteenTemporalSelection",
    "P196.UniformSixRelaxationProbe.Query22PartialProfileTerminalSixthPorts",
    "P196.UniformSixRelaxationProbe.Query22C0FourteenNinthTail",
    "P196.UniformSixRelaxationProbe.Query22C0FourteenTerminalPorts",
    "P196.UniformSixRelaxationProbe.Query22NinthReturnArithmetic",
    "P196.UniformSixRelaxationProbe.Query22C0FourteenNinthReturn",
    "P196.UniformSixRelaxationProbe.Query22C0FourteenTwelveReturnExcluded",
    "P196.UniformSixRelaxationProbe.Query22C0NinePlateauNextBound",
    "P196.UniformSixRelaxationProbe.Query22C0GenericSeventeenPrefix",
    "P196.UniformSixRelaxationProbe.Query22C0GenericSeventeenOneProfile",
    "P196.UniformSixRelaxationProbe.Query22C0GenericSeventeenZeroExcluded",
    "P196.UniformSixRelaxationProbe.Query22C0GenericSeventeenObstruction",
    "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenMiddleSeam",
    "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenThirdLapProfile",
    "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenBackwardPorts",
    "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenFirstBitZero",
    "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenTemporalSelection",
    "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenNinthTail",
    "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenTerminalPorts",
    "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenNinthReturn",
    "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenTwelveReturnExcluded",
    "P196.UniformSixRelaxationProbe.Query22C0ThirteenZeroLateBridge",
    "P196.UniformSixRelaxationProbe.Query22C0ThirteenOneLateBridge",
    "P196.UniformSixRelaxationProbe.Query22C0ThirteenOneExcluded",
    "P196.UniformSixRelaxationProbe.Query22C0ThirteenZeroEarly",
    "P196.UniformSixRelaxationProbe.Query22LateSevenTerminalPorts",
    "P196.UniformSixRelaxationProbe.Query22C0ThirteenZeroReturn",
    "P196.UniformSixRelaxationProbe.Query22C0ThirteenZeroNinePlateau",
    "P196.UniformSixRelaxationProbe.Query22C0ThirteenExcluded",
    "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenThirteenReturn",
    "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenReturnFourteenPorts",
    "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenRowTwentyFour",
    "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenPositiveNinthBackward",
    "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenReturnFourteenBackward",
    "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenFirstNinthCarry",
    "P196.UniformSixRelaxationProbe.Query22C0GenericFourteenZeroSecondCarry"
  ]
}
def sha(path):
    h = hashlib.sha256()
    with Path(path).open('rb') as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b''): h.update(block)
    return h.hexdigest()

def utc(): return datetime.datetime.now(datetime.timezone.utc).isoformat()

def atomic(path, value):
    path = Path(path); path.parent.mkdir(parents=True, exist_ok=True)
    temp = path.with_name(path.name + '.tmp')
    temp.write_text(json.dumps(value, indent=2) + '\n'); temp.replace(path)

def query(args, cwd=REPO): return subprocess.check_output(args, cwd=cwd, text=True).strip()

def imports(source):
    # Every frozen source in this gate uses ordinary single-line headers.
    return re.findall(r'^\s*import\s+([A-Za-z0-9_.]+)\s*$', source.decode('utf-8'), re.M)

def run(name, args, out, env, cwd, wall=1210):
    cpu = min(os.sched_getaffinity(0)); log = out / (name + '.log')
    def limits():
        os.sched_setaffinity(0, {cpu})
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
        resource.setrlimit(resource.RLIMIT_CPU, (1200, 1200))
        resource.setrlimit(resource.RLIMIT_AS, (8 * 1024**3, 8 * 1024**3))
    prior = resource.getrusage(resource.RUSAGE_CHILDREN); start = time.monotonic(); timed_out = False
    with log.open('w') as stream:
        child = subprocess.Popen(args, cwd=cwd, env=env, stdout=stream, stderr=subprocess.STDOUT,
                                 preexec_fn=limits, start_new_session=True)
        try: child.wait(timeout=wall)
        except subprocess.TimeoutExpired:
            timed_out = True; os.killpg(child.pid, signal.SIGKILL); child.wait()
        finally:
            if child.poll() is None: os.killpg(child.pid, signal.SIGKILL); child.wait()
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    result = {'name': name, 'command': args, 'cwd': str(cwd), 'exit_code': child.returncode,
              'wall_timeout': timed_out, 'seconds': time.monotonic() - start,
              'cpu_user_seconds': usage.ru_utime - prior.ru_utime,
              'cpu_system_seconds': usage.ru_stime - prior.ru_stime,
              'max_child_rss_so_far_kib': usage.ru_maxrss, 'cpu_affinity': [cpu],
              'cpu_limit_seconds': 1200, 'wall_limit_seconds': wall,
              'address_space_limit_bytes': 8 * 1024**3, 'LEAN_NUM_THREADS': env['LEAN_NUM_THREADS'],
              'LEAN_PATH': env.get('LEAN_PATH'), 'log': str(log), 'log_sha256': sha(log),
              'status': 'passed' if child.returncode == 0 and not timed_out else 'failed'}
    atomic(out / (name + '.json'), result); print(json.dumps(result), flush=True)
    if result['status'] != 'passed': print(log.read_text()[-20000:], flush=True)
    return result

def audit_axioms(text, endpoints):
    found = {}
    for name, body in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text):
        if name in endpoints:
            assert name not in found, ('Duplicated endpoint audit', name)
            found[name] = [a.strip() for a in body.split(',') if a.strip()]
    for name in re.findall(r"'([^']+)' does not depend on any axioms", text):
        if name in endpoints:
            assert name not in found, ('Duplicated endpoint audit', name)
            found[name] = []
    assert set(found) == set(endpoints), ('Missing endpoint audit', found, endpoints)
    assert all(set(value) <= ALLOWED_AXIOMS for value in found.values())
    return found

def download_pinned_artifact(spec, destination):
    assert not destination.exists(), 'Never overwrite an artifact-recovery attempt'
    url = 'https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/' + str(spec['artifact_id']) + '/zip'
    class NoRedirect(urllib.request.HTTPRedirectHandler):
        def redirect_request(self, req, fp, code, msg, headers, newurl):
            return None
    request = urllib.request.Request(url, headers={
        'Authorization': 'Bearer ' + os.environ['GH_TOKEN'],
        'Accept': 'application/vnd.github+json', 'X-GitHub-Api-Version': '2022-11-28'})
    try:
        response = urllib.request.build_opener(NoRedirect()).open(request, timeout=60)
    except urllib.error.HTTPError as error:
        if error.code not in (301, 302, 303, 307, 308): raise
        location = urllib.parse.urljoin(url, error.headers['Location'])
        assert urllib.parse.urlparse(location).scheme == 'https', 'Non-HTTPS artifact redirect'
        # No credential is included in the redirected request.
        response = urllib.request.urlopen(urllib.request.Request(location), timeout=60)
    total = 0
    with response, destination.open('xb') as stream:
        while True:
            block = response.read(1024 * 1024)
            if not block: break
            total += len(block)
            assert total <= spec['zip_bytes'], 'Artifact exceeds its accepted byte count'
            stream.write(block)
    assert total == spec['zip_bytes'] and sha(destination) == spec['zip_sha256']

def verify_input_files(c, payload, generated):
    for member, binding in c['files'].items():
        path = payload / member
        assert path.is_file() and not path.is_symlink()
        assert (binding['bytes'] is None or path.stat().st_size == binding['bytes']) and sha(path) == binding['sha256'], ('Input bytes changed', member)
    for name, binding in c['targets'].items():
        obj = payload / binding['object']
        if name in generated:
            assert obj.is_file() and sha(obj) == generated[name], ('Target object changed', name)
        else: assert not obj.exists(), ('Unexpected pre-existing target', name)
    expected = {binding['object'] for binding in c['modules'].values()}
    expected.update(c['targets'][name]['object'] for name in generated)
    actual = {p.relative_to(payload).as_posix() for p in (payload / 'lib').rglob('*.olean')}
    assert actual == expected, ('Unexpected object import roots', actual ^ expected)

def run_targets(c, out, payload, compiler, checker, env, receipt, record, generated, check_inputs, execute=run):
    completed = []
    for index, name in enumerate(c['target_order']):
        check_inputs()
        assert completed == c['target_order'][:index]
        assert all(record['targets'][previous]['status'] == 'passed' for previous in completed)
        binding = c['targets'][name]
        assert all(dep in c['modules'] or dep in completed for dep in binding['imports'] if dep.startswith('P196.'))
        source, obj = payload / binding['source'], payload / binding['object']; obj.parent.mkdir(parents=True, exist_ok=True)
        target_receipt = out / ('target-' + str(index) + '.json')
        target = {'status': 'building', 'stage': 'strict_compile', 'module': name,
                  'source': str(source), 'source_sha256': binding['source_sha256'], 'object': str(obj),
                  'endpoints': binding['endpoints'], 'completed_predecessors': list(completed),
                  'predecessor_objects': {previous: generated[previous] for previous in completed}, 'started_utc': utc()}
        record['targets'][name] = target
        def save():
            atomic(target_receipt, target); atomic(receipt, record)
        save()
        try:
            action = execute('strict-build-' + str(index), [str(compiler), '-j1', '-DwarningAsError=true', '-o', str(obj), str(source)], out, env, payload / 'sources')
            record['actions'].append(action); target['build'] = action
            if obj.exists(): target['object_sha256'] = sha(obj)
            save()
            assert action['status'] == 'passed' and action['exit_code'] == 0, ('Strict compilation failed', name)
            assert obj.is_file() and obj.stat().st_size > 0
            generated[name] = sha(obj); obj.chmod(0o444); target['object_sha256'] = generated[name]
            target['build_axioms'] = audit_axioms(Path(action['log']).read_text(), binding['endpoints'])
            target.update(status='strict_build_pass_replay_pending', stage='official_same_object_replay')
            check_inputs(); save()
            action = execute('official-same-object-replay-' + str(index), [str(checker), name], out, env, payload / 'sources')
            record['actions'].append(action); target['replay'] = action
            target['object_unchanged_after_replay'] = sha(obj) == generated[name]; save()
            assert action['status'] == 'passed' and action['exit_code'] == 0, ('Official replay failed', name)
            check_inputs()
            target.update(status='strict_build_and_replay_pass_audit_pending', stage='imported_endpoint_audit')
            audit = out / ('AuditTarget' + str(index) + '.lean')
            audit.write_text('import ' + name + '\n' + ''.join('#print axioms ' + e + '\n' for e in binding['endpoints']))
            target['audit_source_sha256'] = sha(audit); save()
            action = execute('audit-imported-endpoints-' + str(index), [str(compiler), '-j1', '-DwarningAsError=true', str(audit)], out, env, payload / 'sources')
            record['actions'].append(action); target['endpoint_audit'] = action; save()
            assert action['status'] == 'passed' and action['exit_code'] == 0, ('Endpoint audit failed', name)
            target['axioms'] = audit_axioms(Path(action['log']).read_text(), binding['endpoints'])
            assert target['axioms'] == target['build_axioms'] and sha(audit) == target['audit_source_sha256']
            check_inputs()
            target.update(status='passed', stage='complete', source_unchanged=True, object_unchanged=True,
                          strict_object_and_replayed_object_identical=True, completed_utc=utc())
            completed.append(name); record['completed_targets'] = list(completed)
        except BaseException as error:
            target.update(status='failed', error=repr(error), completed_utc=utc())
            record['blocked_targets'] = c['target_order'][index + 1:]
            raise
        finally: save()

def validate_plan(c, repo):
    assert c['lane'] in LANE_TARGETS and c['target_order'] == LANE_TARGETS[c['lane']]
    assert set(c['targets']) == set(c['target_order'])
    context_file = repo / c['accepted_context']['path']
    assert sha(context_file) == c['accepted_context']['sha256'] == CONTEXT_SHA
    context = json.loads(context_file.read_text())
    assert c['modules'] == context['modules'] and len(c['modules']) == c['verified_dependency_count'] == 405
    assert c['artifact']['artifact_id'] == 17797994107
    for member, pin in c['public_files'].items():
        rel = PurePosixPath(member)
        assert not rel.is_absolute() and '..' not in rel.parts
        path = repo / member
        assert path.is_file() and not path.is_symlink()
        assert path.stat().st_size == pin['bytes'] and sha(path) == pin['sha256']
    ready = set(c['modules'])
    for module in c['target_order']:
        row = c['targets'][module]; source = repo / row['public_source_path']
        assert row['source'] == 'sources/' + module.replace('.', '/') + '.lean'
        assert row['object'] == 'lib/' + module.replace('.', '/') + '.olean'
        assert row['source_sha256'] == TARGET_SOURCE_PINS[module] == sha(source)
        assert source.stat().st_size == row['source_bytes']
        assert imports(source.read_bytes()) == row['imports']
        names = re.findall(r'^#print axioms ([A-Za-z0-9_.]+)\s*$', source.read_text(), re.M)
        assert row['audit_namespace'] == TARGET_AUDIT_NAMESPACES[module]
        prefix = TARGET_AUDIT_NAMESPACES[module] + '.'
        full = [n if n.startswith(prefix) else prefix + n for n in names]
        assert full == row['endpoints'] == TARGET_ENDPOINTS[module]
        assert all(n in ready for n in row['imports'] if (n.startswith('P196.') or n in LOCAL_LEAF_MODULES))
        assert module not in ready
        ready.add(module)
    for row in c['modules'].values():
        assert all(n in c['modules'] for n in row['imports'] if (n.startswith('P196.') or n in LOCAL_LEAF_MODULES))
        for kind in ['source', 'object']:
            assert c['files'][row[kind]]['sha256'] == row[kind + '_sha256']
    reached = set()
    def visit(name):
        if name in c['targets']:
            for dep in c['targets'][name]['imports']:
                if (dep.startswith('P196.') or dep in LOCAL_LEAF_MODULES): visit(dep)
        else:
            assert name in c['modules']
            if name in reached: return
            reached.add(name)
            for dep in c['modules'][name]['imports']:
                if (dep.startswith('P196.') or dep in LOCAL_LEAF_MODULES): visit(dep)
    for module in c['target_order']: visit(module)
    assert sorted(reached) == c['target_reachable_project_dependencies']
    assert len(reached) == c['target_reachable_project_dependency_count']
    assert c['dependency_compilation_permitted'] is False and c['dependency_replay_repeated'] is False
    assert c['main_mutation_permitted'] is False
    assert sha(repo / c['restoration_helper']['path']) == c['restoration_helper']['sha256']
    assert sha(repo / c['publication_helper']['path']) == PUBLICATION_HELPER_SHA
    assert len(c['interrupted_native_attempts']) == 2
    for item in c['interrupted_native_attempts']:
        assert item['status'] == 'UNKNOWN_UNCOLLECTED'
        assert sha(repo / item['record_path']) == item['record_sha256']

def main():
    lane, out_arg, expected_manifest = sys.argv[1:4]
    assert lane in LANE_TARGETS
    out = Path(out_arg).resolve()
    assert out == (Path(os.environ['RUNNER_TEMP']) / ('d13-query22-reviewed-successor49-' + lane)).resolve()
    out.mkdir(parents=True, exist_ok=True)
    manifest = DIR / ('source_pins_' + lane + '.json')
    receipt = out / 'strict-object-verification.json'
    assert not receipt.exists() and not (out / 'EXECUTION_GUARD.json').exists()
    assert os.environ['GITHUB_RUN_ATTEMPT'] == '1', 'A rerun requires a distinct reviewed source attempt'
    record = {'status': 'running', 'started_utc': utc(), 'actions': [], 'targets': {}, 'completed_targets': [],
              'source_commit': os.environ['GITHUB_SHA'], 'branch': os.environ['GITHUB_REF_NAME'],
              'lane': lane, 'dependency_compilation': False, 'dependency_replays_repeated': False,
              'old_receipts_rebound': False, 'graph_query_invocations': 0}
    atomic(receipt, record)
    try:
        assert sha(manifest) == expected_manifest
        c = json.loads(manifest.read_text())
        assert c['status'] == 'PREPARED_NEW_TARGETS_ONLY_PENDING_STRICT_BUILD_REPLAY_AUDIT'
        assert c['lane'] == lane and c['branch'] == os.environ['GITHUB_REF_NAME']
        assert c['controller_sha256'] == sha(__file__)
        assert c['expected_compiler_sha256'] == COMPILER_SHA
        assert c['expected_checker_sha256'] == CHECKER_SHA and c['checker_source_commit'] == CHECKER_COMMIT
        assert query(['git', 'rev-parse', 'HEAD']) == os.environ['GITHUB_SHA']
        subprocess.run(['git', 'merge-base', '--is-ancestor', c['original_source_commit'], os.environ['GITHUB_SHA']], cwd=REPO, check=True)
        validate_plan(c, REPO)
        (out / 'source_pins.json').write_bytes(manifest.read_bytes())
        intent = {'status': 'RUNNING', 'invocations': 1, 'lane': lane, 'source_commit': os.environ['GITHUB_SHA'],
                  'run_id': os.environ['GITHUB_RUN_ID'], 'run_attempt': os.environ['GITHUB_RUN_ATTEMPT'],
                  'manifest_sha256': expected_manifest, 'controller_sha256': sha(__file__),
                  'started_utc': utc(), 'native_unknown_attempts_preserved': c['interrupted_native_attempts']}
        with (out / 'EXECUTION_GUARD.json').open('x') as f:
            f.write(json.dumps(intent, indent=2) + '\n'); f.flush(); os.fsync(f.fileno())
        atomic(out / 'RUNNING_INTENT.json', intent)
        helper = runpy.run_path(str(REPO / c['restoration_helper']['path']), run_name='copy_only_accepted384_hosted_plus_local2')
        payload, archive_path, recovery, original_unchanged = helper['restore'](
            c, REPO, out, download_pinned_artifact, sha)
        generated = {}
        def check_inputs():
            assert sha(manifest) == expected_manifest and sha(__file__) == c['controller_sha256']
            assert sha(REPO / c['restoration_helper']['path']) == c['restoration_helper']['sha256']
            for module, row in c['targets'].items():
                assert sha(REPO / row['public_source_path']) == TARGET_SOURCE_PINS[module]
            verify_input_files(c, payload, generated)
            original_unchanged()
        check_inputs()
        record.update(manifest_sha256=expected_manifest, modules=c['modules'], target_order=c['target_order'],
                      target_source_bindings=c['targets'], accepted405_mixed_recovery=recovery,
                      interrupted_native_attempts=c['interrupted_native_attempts'],
                      target_reachable_project_dependency_count=c['target_reachable_project_dependency_count'])
        atomic(out / 'preflight.json', {'status': 'passed', 'manifest_sha256': expected_manifest,
               'verified_dependency_count': 405, 'input_files': len(c['files']),
               'target_order': c['target_order'], 'initial_reachable': c['target_reachable_project_dependency_count'],
               'source_commit': os.environ['GITHUB_SHA'], 'lane': lane,
               'original_partial_master_preserved': True, 'future_imports_rejected': True})
        atomic(receipt, record)
        env = dict(os.environ, LEAN_NUM_THREADS='1')
        env.pop('GH_TOKEN', None)
        compiler = Path(query(['elan', 'which', 'lean'], REPO / 'lean')); assert sha(compiler) == COMPILER_SHA
        checker_root = REPO / 'lean/.lake/lean4checker'
        if not (checker_root / '.git').exists():
            assert not checker_root.exists(), 'Unexpected nonrepository checker cache'
            checker_root.parent.mkdir(parents=True, exist_ok=True)
            action = run('fetch-official-checker', ['git', 'clone', '--depth', '1', '--branch', 'v4.19.0', 'https://github.com/leanprover/lean4checker', str(checker_root)], out, env, REPO)
            record['actions'].append(action); assert action['status'] == 'passed'
        assert query(['git', 'rev-parse', 'HEAD'], checker_root) == CHECKER_COMMIT
        subprocess.run(['git', 'diff', '--exit-code', 'HEAD', '--'], cwd=checker_root, check=True)
        assert query(['git', 'remote', 'get-url', 'origin'], checker_root).removesuffix('.git') == 'https://github.com/leanprover/lean4checker'
        checker = checker_root / '.lake/build/bin/lean4checker'
        if not checker.exists():
            action = run('build-official-checker-only', ['lake', 'build', 'lean4checker'], out, env, checker_root)
            record['actions'].append(action); assert action['status'] == 'passed'
        assert sha(checker) == CHECKER_SHA
        subprocess.run(['git', 'diff', '--exit-code', 'HEAD', '--'], cwd=checker_root, check=True)
        env.update(LEAN_PATH=str(payload / 'lib'), LEAN_SYSROOT=str(compiler.parent.parent))
        record.update(compiler=str(compiler), compiler_sha256=sha(compiler), compiler_version=subprocess.check_output([str(compiler), '--version'], cwd=REPO, env=env, text=True).strip(),
                      checker=str(checker), checker_sha256=sha(checker), checker_commit=CHECKER_COMMIT,
                      LEAN_PATH=env['LEAN_PATH'], LEAN_NUM_THREADS='1', single_complete_import_root=True)
        atomic(receipt, record)
        run_targets(c, out, payload, compiler, checker, env, receipt, record, generated, check_inputs)
        assert sha(compiler) == COMPILER_SHA and sha(checker) == CHECKER_SHA
        subprocess.run(['git', 'diff', '--exit-code', 'HEAD', '--'], cwd=checker_root, check=True); check_inputs()
        record.update(status='passed', completed_utc=utc(), all_input_bytes_unchanged=True,
                      strict_objects_and_replayed_objects_identical=True, scope=c['scope'])
    except BaseException as error:
        record.update(status='failed', completed_utc=utc(), error=repr(error), traceback=traceback.format_exc())
        raise
    finally:
        atomic(receipt, record)
        guard = out / 'EXECUTION_GUARD.json'
        if guard.exists():
            state = json.loads(guard.read_text())
            state.update(status='RETURNED_PASS' if record['status'] == 'passed' else 'RETURNED_FAILURE',
                         receipt_sha256=sha(receipt), completed_utc=utc())
            atomic(guard, state)
    print(json.dumps({'status': record['status'], 'lane': lane,
                      'completed_targets': record['completed_targets'], 'receipt_sha256': sha(receipt)}), flush=True)

if __name__ == '__main__': main()
