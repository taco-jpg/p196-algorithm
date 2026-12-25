#!/usr/bin/env python3
"""Eleven Query18 column targets; all288 accepted pairs are restored copy-only."""
from pathlib import Path, PurePosixPath
import datetime, hashlib, json, os, re, resource, signal, stat, subprocess, sys, time, traceback, zipfile
import urllib.request, urllib.error, urllib.parse
import runpy
REPO = Path.cwd().resolve()
DIR = REPO / 'research/ci/d13_query18_column_stencil'
CONTEXT_SHA = '1820ea65bfbebc4897dd2e57744a7234896bdf270ab407af7527e9a24228b90b'
COMPILER_SHA = '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
CHECKER_SHA = '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
CHECKER_COMMIT = 'e11f65c651edd58d68ba260015d2bfde5102cd7f'
PUBLICATION_HELPER_SHA = 'bbc69e609a9b98519cda5af1b029ab442c354934fc5405326d55a2ffef72c7f2'
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
TARGET_SOURCE_PINS = {
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenRules": "dede28f4f1089fb98edfe95bd003527a1ac3b63e76df5cdd2a9aca2cc5203b10",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenSupport.Part000": "5ce9b2bbe74f35bd29814251e1dd3b7f9095a5c581aa2b70f972cd2acb894729",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenSupport.Part001": "bceaa7114396d60fc837fbcd82b8a1d46b81eff5a4597e69fba2bac81cc137e1",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenSupport.Part002": "cb3575d56416bc84d988304bdae628d466773ebb1daf183c415ad6365f644347",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenSupport.Part003": "94e3cfa1a7eb65a356c41cad5666913b669d4a7d0b6a6c5251227e379fc8bdd8",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenSupport.Part004": "e9e6a3e340abce1477544a3158fc6f224f6b96605c7ebfc35149a4bb591fd221",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenSupport.Part005": "f4cc4ce378cdbca690f5d9c177e9cedb2c47225c172e403d659d30d52fa7f6a9",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenSupport.Part006": "df43c7c25275051eab93a498c9de9aee93a9699573bab7040924d70be104c1e6",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenSupport.Part007": "0613a91d38bc214366d68bdd65458d8d1b535d4962ca4b55d394daf81aa4519a",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenExclusion": "1e603f19521d4e4cd470dfda9d84be51b4ea3e9012752050a5ddb642cf54267a",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenSparseInlets": "33918c1e56d17e22bbece538cc6215e5dbd6779eaf94a8fdeaa1ec419f4fa5dd"
}
TARGET_ENDPOINTS = {
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenRules": [
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.highs_forced"
  ],
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenSupport.Part000": [
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_000",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_001",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_002",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_003",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_004",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_005",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_006",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_007",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_008",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_009",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_010",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_011",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_012",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_013",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_014",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_015",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_016",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_017",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_018",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_019",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_020",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_021",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_022",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_023",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_024",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_025",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_026",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_027",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_028",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_029",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_030",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_031",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_032",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_033",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_034",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_035",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_036",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_037",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_038",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_039",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_040",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_041",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_042",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_043",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_044",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_045",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_046",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_047",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_048",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_049",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_050",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_051",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_052",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_053",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_054",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_055",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_056",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_057",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_058",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_059",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_060",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_061",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_062",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_063"
  ],
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenSupport.Part001": [
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_064",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_065",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_066",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_067",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_068",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_069",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_070",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_071",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_072",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_073",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_074",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_075",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_076",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_077",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_078",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_079",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_080",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_081",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_082",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_083",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_084",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_085",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_086",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_087",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_088",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_089",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_090",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_091",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_092",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_093",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_094",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_095",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_096",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_097",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_098",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_099",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_100",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_101",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_102",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_103",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_104",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_105",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_106",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_107",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_108",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_109",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_110",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_111",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_112",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_113",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_114",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_115",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_116",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_117",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_118",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_119",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_120",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_121",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_122",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_123",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_124",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_125",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_126",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_127"
  ],
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenSupport.Part002": [
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_128",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_129",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_130",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_131",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_132",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_133",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_134",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_135",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_136",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_137",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_138",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_139",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_140",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_141",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_142",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_143",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_144",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_145",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_146",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_147",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_148",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_149",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_150",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_151",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_152",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_153",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_154",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_155",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_156",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_157",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_158",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_159",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_160",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_161",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_162",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_163",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_164",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_165",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_166",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_167",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_168",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_169",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_170",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_171",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_172",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_173",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_174",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_175",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_176",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_177",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_178",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_179",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_180",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_181",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_182",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_183",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_184",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_185",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_186",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_187",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_188",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_189",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_190",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_191"
  ],
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenSupport.Part003": [
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_192",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_193",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_194",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_195",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_196",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_197",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_198",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_199",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_200",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_201",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_202",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_203",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_204",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_205",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_206",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_207",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_208",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_209",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_210",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_211",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_212",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_213",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_214",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_215",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_216",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_217",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_218",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_219",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_220",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_221",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_222",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_223",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_224",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_225",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_226",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_227",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_228",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_229",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_230",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_231",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_232",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_233",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_234",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_235",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_236",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_237",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_238",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_239",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_240",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_241",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_242",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_243",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_244",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_245",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_246",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_247",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_248",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_249",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_250",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_251",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_252",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_253",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_254",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_255"
  ],
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenSupport.Part004": [
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_256",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_257",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_258",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_259",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_260",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_261",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_262",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_263",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_264",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_265",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_266",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_267",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_268",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_269",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_270",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_271",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_272",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_273",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_274",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_275",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_276",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_277",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_278",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_279",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_280",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_281",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_282",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_283",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_284",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_285",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_286",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_287",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_288",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_289",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_290",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_291",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_292",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_293",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_294",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_295",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_296",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_297",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_298",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_299",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_300",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_301",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_302",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_303",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_304",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_305",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_306",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_307",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_308",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_309",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_310",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_311",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_312",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_313",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_314",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_315",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_316",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_317",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_318",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_319"
  ],
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenSupport.Part005": [
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_320",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_321",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_322",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_323",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_324",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_325",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_326",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_327",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_328",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_329",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_330",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_331",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_332",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_333",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_334",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_335",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_336",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_337",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_338",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_339",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_340",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_341",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_342",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_343",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_344",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_345",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_346",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_347",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_348",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_349",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_350",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_351",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_352",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_353",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_354",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_355",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_356",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_357",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_358",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_359",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_360",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_361",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_362",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_363",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_364",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_365",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_366",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_367",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_368",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_369",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_370",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_371",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_372",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_373",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_374",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_375",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_376",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_377",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_378",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_379",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_380",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_381",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_382",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_383"
  ],
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenSupport.Part006": [
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_384",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_385",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_386",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_387",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_388",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_389",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_390",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_391",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_392",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_393",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_394",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_395",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_396",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_397",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_398",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_399",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_400",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_401",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_402",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_403",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_404",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_405",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_406",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_407",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_408",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_409",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_410",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_411",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_412",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_413",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_414",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_415",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_416",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_417",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_418",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_419",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_420",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_421",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_422",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_423",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_424",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_425",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_426",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_427",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_428",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_429",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_430",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_431",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_432",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_433",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_434",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_435",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_436",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_437",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_438",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_439",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_440",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_441",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_442",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_443",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_444",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_445",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_446",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_447"
  ],
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenSupport.Part007": [
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_448",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_449",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_450",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_451",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_452",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_453",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_454",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_455",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_456",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_457",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_458",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_459",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_460",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_461",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_462",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_463",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_464",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_465",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_466",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_467",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_468",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_469",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_470",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_471",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_472",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_473",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_474",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_475",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_476",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_477",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_478",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_479",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_480",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_481",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_482",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_483",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_484",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_485",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_486",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_487",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_488",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_489",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_490",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_491",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_492",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_493",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_494",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_495",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_496",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_497",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_498",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_499",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_500",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_501"
  ],
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenExclusion": [
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.stencil_excluded_with_highs",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.stencil_excluded",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.fields_excluded",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.fields_normalized_excluded"
  ],
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenSparseInlets": [
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.inlets_of_sparse",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.stencil_excluded_sparse",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.fields_excluded_sparse",
    "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.fields_normalized_excluded_sparse"
  ]
}
TARGET_AUDIT_NAMESPACES = {
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenRules": "UniformSixRelaxationProbe.ThirteenSixEighteenTurn",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenSupport.Part000": "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenSupport.Part001": "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenSupport.Part002": "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenSupport.Part003": "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenSupport.Part004": "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenSupport.Part005": "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenSupport.Part006": "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenSupport.Part007": "UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenExclusion": "UniformSixRelaxationProbe.ThirteenSixEighteenTurn",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenSparseInlets": "UniformSixRelaxationProbe.ThirteenSixEighteenTurn"
}
LANE_TARGETS = {
  "chain": [
    "P196.UniformSixRelaxationProbe.ThirteenSixEighteenRules",
    "P196.UniformSixRelaxationProbe.ThirteenSixEighteenSupport.Part000",
    "P196.UniformSixRelaxationProbe.ThirteenSixEighteenSupport.Part001",
    "P196.UniformSixRelaxationProbe.ThirteenSixEighteenSupport.Part002",
    "P196.UniformSixRelaxationProbe.ThirteenSixEighteenSupport.Part003",
    "P196.UniformSixRelaxationProbe.ThirteenSixEighteenSupport.Part004",
    "P196.UniformSixRelaxationProbe.ThirteenSixEighteenSupport.Part005",
    "P196.UniformSixRelaxationProbe.ThirteenSixEighteenSupport.Part006",
    "P196.UniformSixRelaxationProbe.ThirteenSixEighteenSupport.Part007",
    "P196.UniformSixRelaxationProbe.ThirteenSixEighteenExclusion",
    "P196.UniformSixRelaxationProbe.ThirteenSixEighteenSparseInlets"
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
    assert c['modules'] == context['modules'] and len(c['modules']) == c['verified_dependency_count'] == 288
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
    assert out == (Path(os.environ['RUNNER_TEMP']) / ('d13-query18-column-stencil-' + lane)).resolve()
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
        helper = runpy.run_path(str(REPO / c['restoration_helper']['path']), run_name='copy_only_accepted288')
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
                      target_source_bindings=c['targets'], accepted288_recovery=recovery,
                      interrupted_native_attempts=c['interrupted_native_attempts'],
                      target_reachable_project_dependency_count=c['target_reachable_project_dependency_count'])
        atomic(out / 'preflight.json', {'status': 'passed', 'manifest_sha256': expected_manifest,
               'verified_dependency_count': 288, 'input_files': len(c['files']),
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
