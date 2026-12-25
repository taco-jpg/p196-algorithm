#!/usr/bin/env python3
"""Twenty-one factored LowSixZero targets; all297 accepted pairs are copied without proof calls."""
from pathlib import Path, PurePosixPath
import datetime, hashlib, json, os, re, resource, signal, stat, subprocess, sys, time, traceback, zipfile
import urllib.request, urllib.error, urllib.parse
import runpy
REPO = Path.cwd().resolve()
DIR = REPO / 'research/ci/d13_thirteen_six_eighteen_low_six_zero'
CONTEXT_SHA = "b11f5edf96fb4a68eff1e1fe25c0f2da970dd9d9206166050b2c350ab26e632a"
COMPILER_SHA = '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
CHECKER_SHA = '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
CHECKER_COMMIT = 'e11f65c651edd58d68ba260015d2bfde5102cd7f'
PUBLICATION_HELPER_SHA = "dc6a3e64ca95e12ddff476151d62ee91338085d60772de9459193670a06831a3"
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
TARGET_SOURCE_PINS = {
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroSupport.Part000": "5862296daeff4ec3674b318bf9b1949c50732cf872d0b7b6985ea5401d256be6",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroSupport.Part001": "55c99ea1acdc0b1638d4da48348179513e3433a215f3760a5ede3c1a64022ff2",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroSupport.Part002": "e124ad06bf4215bfc5e4e1eb34df5448314b57315a4d1d456f0b08e258df0fb8",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroSupport.Part003": "af689c110c895bb80f22ce3dd2eb39824af227ad3b2f90f12a207a856d4ae3c2",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroSupport.Part004": "1965dccaa469bbe3faf2448347d55ee45982f15ed2b9e63cac70336fd5576271",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroSupport.Part005": "3889841b9215a72d880cf9d52675103c0e7958de7bda6c7be7b87e6056f2fe54",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroSupport.Part006": "770139524b384b352b599175ac5e1b97e4b29dae61f670d3725334c2ff5c8089",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part000": "35b04463f142574f9705aabe2314efa4b82cad35b38ff65b4b19c27d98efc506",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part001": "830c28ecceefb2764e94f79de70ac74a76de0a4b04fb90db536e1308aef15f95",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part002": "4aaf45cb8146fed72320e9a3f5c6426bd79d73aa3ba430085016e292e31e4bbe",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part003": "9ce54e53747af9c961be04624f4b864782d2aefaf5be277b4fe5701d7fd0b32d",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part004": "4f12b5549c86098751fb244ac225af9a037c2b582ae1c845f6f24ba58a732993",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part005": "538d243cdc23b41293d8c617061e18bd9697b126640432464290d16a50b90acf",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part006": "a2efa72b931e157a6f833f870bfc99b82bb8616950192ef047838cdf03d54094",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part007": "0e060403ef313d90921e0f56ea6eb5e9fbacf9fef7ca328cc40268e4dc992d11",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part008": "b3bfd4bd7d0db343dc95a07530f2917266cc02322e5e7a76c5d125e717a61f80",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part009": "7c8f5ad648d726fe916a3a0dc1f9c41128b88b82ab0384ec5677387c38ebe9f6",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part010": "02fd2ea0325098c102499884bfd5bd5c80c91ff83348b7c3458238a03d663881",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part011": "b53efae99772a78b9f0f172cf0e9afb66c892eea58441658ea9113090b62c629",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part012": "e9502465c9460038359176ff2ba7339e55b08b389d022b4c176b607f4cad3f24",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZero": "6a8e438963a5d0368404b44fe44400599d8c416a18621e791171bdb4ba052f93"
}
TARGET_ENDPOINTS = {
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroSupport.Part000": [
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_000",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_001",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_002",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_003",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_004",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_005",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_006",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_007",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_008",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_009",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_010",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_011",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_012",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_013",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_014",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_015",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_016",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_017",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_018",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_019",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_020",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_021",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_022",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_023",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_024",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_025",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_026",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_027",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_028",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_029",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_030",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_031",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_032",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_033",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_034",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_035",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_036",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_037",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_038",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_039",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_040",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_041",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_042",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_043",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_044",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_045",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_046",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_047",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_048",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_049",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_050",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_051",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_052",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_053",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_054",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_055",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_056",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_057",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_058",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_059",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_060",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_061",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_062",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_063"
  ],
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroSupport.Part001": [
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_064",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_065",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_066",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_067",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_068",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_069",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_070",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_071",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_072",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_073",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_074",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_075",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_076",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_077",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_078",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_079",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_080",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_081",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_082",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_083",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_084",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_085",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_086",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_087",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_088",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_089",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_090",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_091",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_092",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_093",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_094",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_095",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_096",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_097",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_098",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_099",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_100",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_101",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_102",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_103",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_104",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_105",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_106",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_107",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_108",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_109",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_110",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_111",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_112",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_113",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_114",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_115",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_116",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_117",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_118",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_119",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_120",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_121",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_122",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_123",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_124",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_125",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_126",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_127"
  ],
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroSupport.Part002": [
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_128",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_129",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_130",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_131",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_132",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_133",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_134",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_135",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_136",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_137",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_138",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_139",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_140",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_141",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_142",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_143",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_144",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_145",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_146",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_147",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_148",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_149",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_150",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_151",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_152",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_153",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_154",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_155",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_156",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_157",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_158",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_159",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_160",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_161",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_162",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_163",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_164",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_165",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_166",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_167",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_168",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_169",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_170",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_171",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_172",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_173",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_174",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_175",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_176",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_177",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_178",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_179",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_180",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_181",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_182",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_183",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_184",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_185",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_186",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_187",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_188",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_189",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_190",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_191"
  ],
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroSupport.Part003": [
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_192",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_193",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_194",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_195",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_196",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_197",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_198",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_199",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_200",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_201",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_202",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_203",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_204",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_205",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_206",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_207",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_208",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_209",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_210",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_211",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_212",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_213",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_214",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_215",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_216",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_217",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_218",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_219",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_220",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_221",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_222",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_223",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_224",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_225",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_226",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_227",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_228",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_229",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_230",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_231",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_232",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_233",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_234",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_235",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_236",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_237",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_238",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_239",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_240",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_241",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_242",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_243",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_244",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_245",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_246",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_247",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_248",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_249",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_250",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_251",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_252",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_253",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_254",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_255"
  ],
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroSupport.Part004": [
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_256",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_257",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_258",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_259",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_260",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_261",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_262",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_263",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_264",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_265",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_266",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_267",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_268",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_269",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_270",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_271",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_272",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_273",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_274",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_275",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_276",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_277",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_278",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_279",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_280",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_281",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_282",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_283",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_284",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_285",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_286",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_287",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_288",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_289",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_290",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_291",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_292",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_293",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_294",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_295",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_296",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_297",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_298",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_299",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_300",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_301",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_302",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_303",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_304",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_305",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_306",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_307",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_308",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_309",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_310",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_311",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_312",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_313",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_314",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_315",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_316",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_317",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_318",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_319"
  ],
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroSupport.Part005": [
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_320",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_321",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_322",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_323",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_324",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_325",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_326",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_327",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_328",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_329",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_330",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_331",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_332",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_333",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_334",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_335",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_336",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_337",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_338",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_339",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_340",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_341",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_342",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_343",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_344",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_345",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_346",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_347",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_348",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_349",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_350",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_351",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_352",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_353",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_354",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_355",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_356",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_357",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_358",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_359",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_360",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_361",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_362",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_363",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_364",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_365",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_366",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_367",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_368",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_369",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_370",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_371",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_372",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_373",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_374",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_375",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_376",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_377",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_378",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_379",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_380",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_381",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_382",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_383"
  ],
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroSupport.Part006": [
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_384",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_385",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_386"
  ],
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part000": [
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_004",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_009",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_010",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_008",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_014",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_015",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_013",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_016",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_012",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_020",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_021",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_019",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_023",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_024",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_022",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_018"
  ],
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part001": [
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_028",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_029",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_027",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_031",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_032",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_030",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_026",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_033",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_025",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_017",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_011",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_007",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_034",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_006",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_035",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_005"
  ],
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part002": [
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_003",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_036",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_002",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_041",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_046",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_047",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_045",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_050",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_053",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_054",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_052",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_056",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_057",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_055",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_051",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_049"
  ],
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part003": [
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_064",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_065",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_063",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_067",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_068",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_066",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_062",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_069",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_061",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_072",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_073",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_071",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_075",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_076",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_074",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_070"
  ],
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part004": [
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_060",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_080",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_081",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_079",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_083",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_084",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_082",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_078",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_085",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_077",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_059",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_091",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_092",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_090",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_094",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_095"
  ],
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part005": [
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_093",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_089",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_101",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_102",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_100",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_104",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_105",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_103",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_099",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_108",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_109",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_107",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_111",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_112",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_110",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_106"
  ],
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part006": [
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_098",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_117",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_118",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_116",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_120",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_121",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_119",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_115",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_124",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_125",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_123",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_127",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_128",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_126",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_122",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_114"
  ],
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part007": [
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_133",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_134",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_132",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_136",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_137",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_135",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_131",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_140",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_141",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_139",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_143",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_144",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_142",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_138",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_130",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_148"
  ],
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part008": [
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_149",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_147",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_151",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_152",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_150",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_146",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_155",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_156",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_154",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_158",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_159",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_157",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_153",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_145",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_129",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_113"
  ],
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part009": [
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_097",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_162",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_163",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_161",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_165",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_166",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_164",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_160",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_096",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_088",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_170",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_171",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_169",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_173",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_174",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_172"
  ],
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part010": [
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_168",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_177",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_178",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_176",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_180",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_181",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_179",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_175",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_167",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_087",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_183",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_184",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_182",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_086",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_058",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_048"
  ],
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part011": [
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_044",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_185",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_043",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_186",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_042",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_040",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_187",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_039",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_189",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_194",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_195",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_193",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_197",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_198",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_196",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_192"
  ],
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part012": [
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_199",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_191",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_200",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_190",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_188",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_038",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_201",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_037",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_001",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_202",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_000"
  ],
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZero": [
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.stencil_excluded_low_six_zero",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.inlet_six_forced_one",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.fields_excluded_low_six_zero",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.fields_normalized_excluded_low_six_zero"
  ]
}
TARGET_AUDIT_NAMESPACES = {
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroSupport.Part000": "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroSupport.Part001": "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroSupport.Part002": "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroSupport.Part003": "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroSupport.Part004": "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroSupport.Part005": "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroSupport.Part006": "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part000": "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part001": "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part002": "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part003": "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part004": "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part005": "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part006": "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part007": "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part008": "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part009": "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part010": "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part011": "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part012": "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZero": "UniformSixRelaxationProbe.ThirteenSixEighteenTurn"
}
LANE_TARGETS = {
  "chain": [
    "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroSupport.Part000",
    "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroSupport.Part001",
    "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroSupport.Part002",
    "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroSupport.Part003",
    "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroSupport.Part004",
    "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroSupport.Part005",
    "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroSupport.Part006",
    "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part000",
    "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part001",
    "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part002",
    "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part003",
    "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part004",
    "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part005",
    "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part006",
    "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part007",
    "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part008",
    "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part009",
    "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part010",
    "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part011",
    "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part012",
    "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZero"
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
    assert c['modules'] == context['modules'] and len(c['modules']) == c['verified_dependency_count'] == 297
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
        assert all(n in ready for n in row['imports'] if n.startswith('P196.'))
        assert module not in ready
        ready.add(module)
    for row in c['modules'].values():
        assert all(n in c['modules'] for n in row['imports'] if n.startswith('P196.'))
        for kind in ['source', 'object']:
            assert c['files'][row[kind]]['sha256'] == row[kind + '_sha256']
    reached = set()
    def visit(name):
        if name in c['targets']:
            for dep in c['targets'][name]['imports']:
                if dep.startswith('P196.'): visit(dep)
        else:
            assert name in c['modules']
            if name in reached: return
            reached.add(name)
            for dep in c['modules'][name]['imports']:
                if dep.startswith('P196.'): visit(dep)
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
    assert out == (Path(os.environ['RUNNER_TEMP']) / ('d13-thirteen-six-eighteen-low-six-zero-' + lane)).resolve()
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
        helper = runpy.run_path(str(REPO / c['restoration_helper']['path']), run_name='copy_only_accepted297')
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
                      target_source_bindings=c['targets'], accepted297_recovery=recovery,
                      interrupted_native_attempts=c['interrupted_native_attempts'],
                      target_reachable_project_dependency_count=c['target_reachable_project_dependency_count'])
        atomic(out / 'preflight.json', {'status': 'passed', 'manifest_sha256': expected_manifest,
               'verified_dependency_count': 297, 'input_files': len(c['files']),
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
