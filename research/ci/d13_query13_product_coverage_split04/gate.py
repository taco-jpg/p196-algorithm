#!/usr/bin/env python3
"""32 source-split Query13 coverage targets; all245 accepted dependencies are restored by exact copy only."""
from pathlib import Path, PurePosixPath
import datetime, hashlib, json, os, re, resource, signal, stat, subprocess, sys, time, traceback, zipfile
import urllib.request, urllib.error, urllib.parse
import runpy
REPO = Path.cwd().resolve()
DIR = REPO / 'research/ci/d13_query13_product_coverage_split04'
CONTEXT_SHA = '11d11a0d2f741b3e4bf31cd3b663e691a294b6c05e93ff2b31ea59eb17865316'
COMPILER_SHA = '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
CHECKER_SHA = '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
CHECKER_COMMIT = 'e11f65c651edd58d68ba260015d2bfde5102cd7f'
PUBLICATION_HELPER_SHA = 'bbc69e609a9b98519cda5af1b029ab442c354934fc5405326d55a2ffef72c7f2'
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
TARGET_SOURCE_PINS = {
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Alphabet": "5b466ec75b0aaa94def133d4e6b9f84362e5d3712c42792869976fa0b13abfe9",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.ParentHistories": "a51ad98f412fac2b8b5b4a496ede1614198d2c7cbd5aa8479974325fbd7503e6",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.ParentOutgoing": "c7612610dbc6eba0be69aceb731c21de2e905a9bad00d32a0ec2c7aee7eef4cb",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.ProductPayload": "5ef92d8c54801b2caadac8ae4d6b09feead01a6b38fe47d80cfb4eb744d5794d",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.ProductOutgoing": "4fb691284bf022fb98fc2897a25463d4eacef15b0187b45e800fd1e347265e07",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.CanonicalSeeds": "c2427e965fccab333fd2a22687f08f1e01d4188d8099d9d77591ab0d635c95f5",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Definitions": "2f76fc5d4f8f4132caa902dfe66fef3b9dbd2aca2627dd108854487ce748a195",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate000": "d02cbb6eacdfff051ccfde973261436e565fa7b2dc499a026fe74d33afcb4ea2",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate001": "1929899ef6e0dc9281cea800339c1a44b167713e0a37b1494b734e7d0afb1802",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate002": "a1b480cb8b16db339a5f16027c5091bbd20b02776bcb21128445ace2aabcc28f",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate003": "2aba0916a4c038f83dd9a7810e48d59d90dcd22f7bee60fbe8828c4855d5c08d",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate004": "e3e036f89dd8871606c756a32a02f02c549a28a753c56b79dd6843069b3a645d",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate005": "995f85eeb85312654fdf6b329437591d98157a120678f5c8f054fa8a546e306a",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate006": "e5d8687452cbdc62888687e21997758eda6d050495e24f52930eb80d682224db",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate007": "f0507b3af5a26b32008ce58a15ea1ade70e65dab72ad46ad6ded2d7c57efe105",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate008": "a205559f390bc1f05bcb892b55b14c96a9f5f4205649465fc7adfb3d31b368f4",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009": "4bb9978514fdaa93d4b8b4f35fea01a834d6581ecdf8d6fc9ec450568dd4ee03",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate010": "27da61a4b72ea33a2b459e8647dd1d8ff5867683e75a576a1c2288bdbfc89ada",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate011": "b1cfe89e161ad2727ef32ac86b3a0e52643b8e83f4250bba572e0ffcbb8a9696",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate012": "f8df7d26af8170fa8a413cf039d0308c32a4da69e594c67b687f15c3ab0f5a57",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate013": "9b6422c8a1b44e6d228e67a19af82ebecf7c52f90219c80961b4c5fbf26202bd",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate014": "7f4bb8804e4c53a6487deb45b0fcd41b4b998974370db668234b6b3918e0bb2c",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate015": "b2a66be7e87ce107fd6259217facf338472db617f9c0bbce317c9770214731cb",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate016": "d9a774b297d9d843103635e4425aefa8695af38d9a4d5a5af6887b563cd850a7",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate017": "5a13e04d40d3807bac885d36eb1bdd79670c57fa15e7866aa693848df5ffa1cd",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate018": "124895b4561e04705e18929f965e5ad561c5265858e509101ee6dd2f1140ac0b",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate019": "c2f663d5f1480e2d11bc17eb4250f4baa95aecef3cbe47e4b57c64a470b1524a",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate020": "0b8cc6408839c34318a4523718bff2907836967f9aac74ce05d66fb9331b3087",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate021": "48698cae2daaffed65adde06da1b196964803c3fc0118768f6c8247e56b835a5",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate022": "b8ffde2d5d4b50a534466213faa17ae829cd348fa3099e26b911a90489a0cb56",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate023": "8878d50f3f08abf5dcc8204cd0390fcd86f5ee50ab7ccc53ca8a45e982b3a34a",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoverage": "ed59f6003cc401cab17154d2c23fe8879a67a77f0cb1599a29e7888ec2bead28"
}
TARGET_ENDPOINTS = {
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Alphabet": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.originalIdData",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.boundaryData"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.ParentHistories": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.parentHistoryData"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.ParentOutgoing": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.parentOutgoingData"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.ProductPayload": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.productPayloadData"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.ProductOutgoing": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.productOutgoingData"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.CanonicalSeeds": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.canonicalSeedData"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Definitions": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.CoreBlock",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RowBlock",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.SeedBlock"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate000": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.core_block_000",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.core_block_001",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.core_block_002",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.core_block_003",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.core_block_004",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.core_block_005",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.core_block_006",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.core_block_007",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.core_block_008",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.core_block_009",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_000",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_001",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_002",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_003",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_004",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_005"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate001": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_006",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_007",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_008",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_009",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_010",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_011",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_012",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_013",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_014",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_015",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_016",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_017",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_018",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_019",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_020",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_021"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate002": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_022",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_023",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_024",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_025",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_026",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_027",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_028",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_029",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_030",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_031",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_032",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_033",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_034",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_035",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_036",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_037"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate003": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_038",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_039",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_040",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_041",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_042",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_043",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_044",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_045",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_046",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_047",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_048",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_049",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_050",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_051",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_052",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_053"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate004": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_054",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_055",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_056",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_057",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_058",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_059",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_060",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_061",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_062",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_063",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_064",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_065",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_066",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_067",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_068",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_069"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate005": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_070",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_071",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_072",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_073",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_074",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_075",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_076",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_077",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_078",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_079",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_080",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_081",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_082",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_083",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_084",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_085"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate006": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_086",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_087",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_088",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_089",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_090",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_091",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_092",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_093",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_094",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_095",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_096",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_097",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_098",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_099",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_100",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_101"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate007": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_102",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_103",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_104",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_105",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_106",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_107",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_108",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_109",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_110",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_111",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_112",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_113",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_114",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_115",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_116",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_117"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate008": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_118",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_119",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_120",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_121",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_122",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_123",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_124",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_125",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_126",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_127",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_128",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_129",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_130",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_131",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_132",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_133"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_134",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_135",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_136",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_137",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_138",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_139",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_140",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_141",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_142",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_143",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_144",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_145",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_146",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_147",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_148",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_149"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate010": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_150",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_151",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_152",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_153",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_154",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_155",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_156",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_157",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_158",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_159",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_160",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_161",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_162",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_163",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_164",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_165"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate011": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_166",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_167",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_168",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_169",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_170",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_171",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_172",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_173",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_174",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_175",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_176",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_177",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_178",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_179",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_180",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_181"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate012": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_182",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_183",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_184",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.row_block_185",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_000",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_001",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_002",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_003",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_004",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_005",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_006",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_007",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_008",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_009",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_010",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_011"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate013": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_012",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_013",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_014",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_015",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_016",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_017",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_018",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_019",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_020",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_021",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_022",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_023",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_024",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_025",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_026",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_027"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate014": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_028",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_029",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_030",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_031",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_032",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_033",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_034",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_035",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_036",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_037",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_038",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_039",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_040",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_041",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_042",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_043"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate015": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_044",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_045",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_046",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_047",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_048",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_049",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_050",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_051",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_052",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_053",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_054",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_055",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_056",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_057",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_058",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_059"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate016": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_060",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_061",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_062",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_063",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_064",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_065",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_066",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_067",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_068",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_069",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_070",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_071",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_072",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_073",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_074",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_075"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate017": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_076",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_077",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_078",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_079",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_080",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_081",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_082",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_083",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_084",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_085",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_086",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_087",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_088",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_089",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_090",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_091"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate018": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_092",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_093",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_094",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_095",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_096",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_097",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_098",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_099",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_100",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_101",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_102",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_103",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_104",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_105",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_106",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_107"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate019": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_108",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_109",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_110",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_111",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_112",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_113",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_114",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_115",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_116",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_117",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_118",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_119",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_120",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_121",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_122",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_123"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate020": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_124",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_125",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_126",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_127",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_128",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_129",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_130",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_131",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_132",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_133",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_134",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_135",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_136",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_137",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_138",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_139"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate021": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_140",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_141",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_142",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_143",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_144",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_145",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_146",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_147",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_148",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_149",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_150",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_151",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_152",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_153",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_154",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_155"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate022": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_156",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_157",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_158",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_159",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_160",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_161",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_162",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_163",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_164",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_165",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_166",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_167",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_168",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_169",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_170",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_171"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate023": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_172",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_173",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_174",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_175",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_176",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_177",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_178",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_179",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_180",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_181",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_182",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_183",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.seed_block_184"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoverage": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.data_shape",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.core_rows_exact",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.observations_encoded",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.rows_certified",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.canonical_seeds",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.certificate",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.successor_complete"
  ]
}
LANE_TARGETS = {
  "coverage": [
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Alphabet",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.ParentHistories",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.ParentOutgoing",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.ProductPayload",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.ProductOutgoing",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.CanonicalSeeds",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Definitions",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate000",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate001",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate002",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate003",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate004",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate005",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate006",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate007",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate008",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate010",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate011",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate012",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate013",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate014",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate015",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate016",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate017",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate018",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate019",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate020",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate021",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate022",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate023",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoverage"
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
    assert c['modules'] == context['modules'] and len(c['modules']) == c['verified_dependency_count'] == 245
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
        # Split modules intentionally share the original public namespace.
        full = names
        assert all(n.startswith('UniformSixRelaxationProbe.SavedQuery13ProductCoverage.') for n in full)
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
    assert out == (Path(os.environ['RUNNER_TEMP']) / ('d13-query13-product-coverage-split-' + lane)).resolve()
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
        helper = runpy.run_path(str(REPO / c['restoration_helper']['path']), run_name='copy_only_accepted245')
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
                      target_source_bindings=c['targets'], accepted245_recovery=recovery,
                      interrupted_native_attempts=c['interrupted_native_attempts'],
                      target_reachable_project_dependency_count=c['target_reachable_project_dependency_count'])
        atomic(out / 'preflight.json', {'status': 'passed', 'manifest_sha256': expected_manifest,
               'verified_dependency_count': 245, 'input_files': len(c['files']),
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
