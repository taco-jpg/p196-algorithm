#!/usr/bin/env python3
"""Build complete review input from restored91fb data and preserved source960 preparation.

Read-only with respect to every input and the canonical checkout. No acquisition,
preparer, coordinator, transaction, Git command, native gate or test is invoked.
The carrier is review input, never component/native/main acceptance.
"""
from __future__ import annotations
import argparse
import base64
import datetime as dt
import gzip
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import signal
import stat
import sys
import time
import traceback

R = Path('/workspace/library-files/.p196-review104')
TARGET = R / 'final_union'
EXTERNAL = Path('/workspace/library-files/.p196-continuation104')
SELF = EXTERNAL / 'continuation_preparation_01/controls/build_retained_export_review_carrier.py'
OUT = EXTERNAL / 'review_carrier'
PREPARATION = R / 'continuation_preparation_01/source_preparation'
MATERIALIZATION = R / 'continuation_preparation_01/materialization/materialization-receipt.json'
RESTORATION = EXTERNAL / 'restoration/restoration-receipt.json'
BINDING = EXTERNAL / 'retained_export_restoration_bindings/binding-receipt.json'
INTAKE = EXTERNAL / 'retained_export_diagnostic_intake'
RETAINED_RECOVERY = EXTERNAL / 'retained_source_recovery'
WRAPPER_INTAKE = EXTERNAL / 'retained_source_wrapper_intake'
OP6 = R / 'operational_custody6_preparation'
OP6_COMPONENT = OP6 / 'component'
OP6_CALLER = OP6 / 'caller'
CAPTURE = R / 'native_custody_navigation_new_capture_01/captured'
BUILDER_PORT = R / 'native_custody_navigation_new_capture_01/builder_port'
DOC_WORK = R / 'current_navigation_snapshot_clarification_component_01'
REPORT_COMPONENT = R / 'report170_component_preparation/component'
COLLECTION_ROOTS = [CAPTURE, BUILDER_PORT, DOC_WORK / 'packet', DOC_WORK / 'control', REPORT_COMPONENT]
TREE = '89f8e643cce4ff8a71b8b151a4cd8b390686ca9b'
HEAD = 'f1456b7c541ac609c61e2124121ae82f9aeb8712'
SPEC = 'f2fe5139d5f2e2919a6edb922c9fd10a1f9dfb6d'
MAP = 'docs/history/physical_migration.json'
MAP_PIN = {'bytes': 56438118, 'sha256': '51408907cfdc47fe6f87fc357d72425f7bf26fda6c07e4d489dbf78c6f14f5f2', 'git_blob': '68520373f2a5ef34561654eb4d65b8aec4a71b91'}
COORDINATOR_PIN = {'bytes': 44235, 'sha256': '29b728dbdd9e88f9730ca5e6cb7c6948a7a239ca547f340d646ddcecaa63fc78', 'git_blob': '5500a31441cd270b7c30e38e78889969f7022da1'}
SOURCE_RECEIPT_PIN = {'bytes': 12233, 'sha256': '49ac02b7f546a4f82aae035866b61a85f74050fbcd3cc8d44aa43ccad12f4180', 'git_blob': '8b62922d9a81b5ec9c928894c126758e04ada78a'}
COLLECTION_PIN = {'bytes': 191649, 'sha256': '2cb47c200b43c6bb807e8f4e149ba64999e8977dbbb978ccdd93dbfc5ef272ed', 'git_blob': 'db94310581583e70bfc0818e93282aaae385b727'}
MATERIALIZATION_PIN = {'bytes': 17040, 'sha256': '3778bcd8e8376bbc0038667a2e0b2aa56d5fdca06b99d7d0eb4bd6e00bee7ee1', 'git_blob': '7ceaab3332aa72d4bb23d6563490df031977bccb'}
RESTORER_PIN = {'bytes': 52276, 'sha256': '9a579971849a1c3caf58fe8e85ad86de7cdbff857bb90e53ffc1ff6b7d5ab490', 'git_blob': '4dead009193c3f52f6e4dd1b7c9ef10ef17eeae3'}
BINDER_PIN = {'bytes': 28239, 'sha256': 'a14490996bf655602f9c81a987377cb1c0d056bc3773bee7504ff2be93961781', 'git_blob': '79673b87cb5a37eabdbbf5454d58cde89f7978cd'}
INTAKE_PIN = {'bytes': 20551, 'sha256': '60a1df0a2f542c91ad166cd888e2ff519cb384aadcc2266bc04ec478be230406', 'git_blob': '68022c69bb8725706e5d39816c90d58f84097dc7'}
OP6_CALLER_PIN = {'bytes': 38051, 'sha256': '8bbc5226f3aa7df570fb49162e976dee37b1c9a1e8a451c816d1d317f35d0d0b', 'git_blob': 'f1e059e5c40bd0c3fe2d881156e348d7d83a8172'}
OP6_PREPARER_PIN = {'bytes': 18443, 'sha256': '84eaa32be8e989e7604ebbf566d75c28e217e5af0780a294542f57b9bd2fb858', 'git_blob': 'efa8fe013e265900181d666bd5d9c570cdcfe496'}
NATIVE_PIN = {'bytes': 3378716, 'sha256': 'eba7471764c0486024d78e75c852906b095f59526d7a9a111625e403ae9129fd', 'git_blob': '010e1675c005b978821313fbdc0481ebec825fc4'}
NATIVE_IDENTITY = '735ac8fe477be29aee2446a8998f81cd6dd1cf9382338073c643222be29db3e5'
SOURCE_CONTROLLER = '960bf3fbbc1b4ffe29eeb256422981fbd782e0ad'
SOURCE_OBSERVATION = {'git_blob': '43472db89afb15d180648c7cb00a7fcd25d37986', 'bytes': 177327, 'sha256': '8765ace26907eca75af8ebebdbcc71c90abffa3698ec1aacec7d9a97944ddc24'}
ORIGINAL_OUTER_ZIP = {'bytes': 1335380336, 'sha256': 'a2b96353f9d362281e6a33d87e93872ba47f427416b52501b4c43ca392e9b6cf'}
ORIGINAL_INNER_ARCHIVE = {'bytes': 1325554574, 'sha256': '996d420c21b2ed7fb1a40fb39ddbf55ba066e4f6c85a2fdc6eccedcc8ac0a65a', 'git_blob': '82616cbc0b76744027914698e24e74bcc31596d2'}
RECOVERY_SOURCE_PIN = {"bytes":47999,"sha256":"42c71667de6c27031d2c4376af62da77a1dc8ba4fe32b4a6d15fec435278daf2","git_blob":"c7772fee07cb58427739f04d491799bf714eda00"}
WRAPPER_SOURCE_PIN = {"bytes":24360,"sha256":"bfc0039d40c495a2f7db308923f7b043fd0252a20dc2b839df4a8bcb0a6b8bf8","git_blob":"c074af114d2284857cbb3c52e55a509bba34de4d"}
DIAGNOSTIC_PIN = {"bytes":973389,"sha256":"1b3629dff7eaf9b6545f5c129b28bb0178350eb680f540a88d75ae7f8a64584f","git_blob":"bb3ea00dbc362cd169e41878e0a301d812b48a98"}
ORIGINAL_FAILURE_PIN = {"bytes":8686,"sha256":"3f85294efa0e7a132643f8c5ab503625896aefa37fa7922a7fda4470d083be33","git_blob":"a63dfccfca8f7ebae0070bab9849e66b495de2d2"}
LEGACY_INPUT_PINS = {
    "caller_requests/restoration/request.json": {
        "bytes": 2279,
        "sha256": "080db949caf28da30908785c795ea79e8f018b365ae34ca38ce334cf1c98fa9f",
        "git_blob": "9e89095bdea90856ff196a4ba35519fcb1c52c0a"
    },
    "intake/receipt.json": {
        "bytes": 3270,
        "sha256": "d0313531406e6155d20ea47d131512d6fdfd738ddc62849e8cec52367ad77e72",
        "git_blob": "7fd39853c4e49f2ca078092ccc46bac7b1fa7f04"
    },
    "intake/request.json": {
        "bytes": 861,
        "sha256": "c1f4b4417c20be25635794aff73a299e66f13f67257dfa3e6dfd7cf35cc5eeb3",
        "git_blob": "a2e65083fd187cdfbd778f584214d5072788d94e"
    },
    "intake/source-workspace/extracted-members.json": {
        "bytes": 10609,
        "sha256": "038247b124d31377782020fefc9061c2fc6e60a2e4208986cc66196a3fba0aaa",
        "git_blob": "60f803e191871f39cddc665a6b599ae99badaf53"
    },
    "intake/source-workspace/provider-artifact.json": {
        "bytes": 768,
        "sha256": "1cde628987c881ec32138414ffa5dfd17ed52a9393caffae9d7a1e6781e3d452",
        "git_blob": "d24feb840f7087374647c478fae46b12b63245a9"
    },
    "intake/source-workspace/provider-job.json": {
        "bytes": 3774,
        "sha256": "d12cec7521a4ad064a38d8839bf2a025705d68704f6d5f26c2ed8a37b9dc7e2e",
        "git_blob": "9168837f94e02b4e2ee6b1df3bbc89c1f2695333"
    },
    "intake/source-workspace/provider-jobs.json": {
        "bytes": 3801,
        "sha256": "9f25075aaa826ed6d667d96077f2b357c77b2c774f96350b1ca77a09640152a3",
        "git_blob": "206d17a849c1fefcb13c41823753ec73007d9c09"
    },
    "intake/source-workspace/provider-run.json": {
        "bytes": 12576,
        "sha256": "cd514b1ae44571175ec89f9315f5b4bc206b5c1ee8122582f42207e9bf86be6f",
        "git_blob": "54c4c919819f6c9302a135fec779e93d8a0ba36d"
    },
    "workspace_restoration_bindings/binding-receipt.json": {
        "bytes": 13637,
        "sha256": "4d8eed42c6dc8c5f0f8a64550934be37f068fb93fb7e9014b947e85aeb16038c",
        "git_blob": "787790e2c8f33f96dc567769d21422148ff0c659"
    },
    "workspace_restoration_bindings/derived-provider-custody.json": {
        "bytes": 46207,
        "sha256": "752a4ed5f41fb7a1fb116f9be7173366d974b7f6edb2c28a6485ff270a70dc84",
        "git_blob": "f3aa1e35b997c74cead5a4e4f9b22dc9f266a974"
    },
    "workspace_restoration_bindings/original-export-receipt.json": {
        "bytes": 10003,
        "sha256": "63e78480464ae1f7f106640e0cda721f22dcaea8931ead6be3714ddff43da965",
        "git_blob": "854d8d5f8c56aac0e780c582208c305731ca7c06"
    },
    "workspace_restoration_bindings/restorer-request.json": {
        "bytes": 4860,
        "sha256": "0f1986912b4db4dc733c777d09889b9b31ab4b3187dbd90ce7c675651aaa883d",
        "git_blob": "0900e8edcc007f8104595313eb8e045c22ffe3f1"
    },
    "workspace_restoration_bindings/root-request.json": {
        "bytes": 2279,
        "sha256": "080db949caf28da30908785c795ea79e8f018b365ae34ca38ce334cf1c98fa9f",
        "git_blob": "9e89095bdea90856ff196a4ba35519fcb1c52c0a"
    }
}
ORIGINAL_SOURCE_ZIP = {"bytes":1335380336,"git_blob":"1f610b443c3d486fa0b17248550225dbd3e2b1e3","sha256":"a2b96353f9d362281e6a33d87e93872ba47f427416b52501b4c43ca392e9b6cf"}
WRAPPER_PARENT = {
    "run_id": 51775395714, "attempt": 1, "job_id": 160062232769,
    "controller_commit": "50ed2a97958df442e1ec1ac7b58d901c44ee8513",
    "artifact_id": 17845045214,
    "artifact_name": "p196-source-restoration-original-intake-51775395714-1",
    "zip": {"bytes": 1335380492,
            "sha256": "5a48e1f96c0385a3bfd796b003a74f6d04e3fdcd8f8f9fd72a713d2c25f5dadc"}}
WRAPPER_STEPS = (
    (6, "Acquire the original successful source workspace", "success"),
    (7, "Bind the verified original workspace restoration", "success"),
    (8, "Restore the actual Git index and prepared source components", "failure"),
    (13, "Preserve all observed external continuation evidence", "success"),
    (14, "Retain the original downloaded ZIP or partial download", "success"),
    (16, "Upload the complete source restoration checkpoint", "success"))

# Current-route pins are distinct from the preserved source960 / 50ed contracts above.
CURRENT_ROUTE = json.loads(r'''{
  "authoring_source": {
    "git_blob": "68cc00f559e82a299fffc352ec2ea8cceb06b2e2",
    "bytes": 366860,
    "sha256": "6463d9f4c46e7896b0cf29974791a6336665e8260e1e00922811efea5cc6d410"
  },
  "actual_diagnostic_custody": {
    "git_blob": "9e3b9198ba5282cae5bab2a5f872a8f2d7e07104",
    "bytes": 2595959,
    "sha256": "e76ffedff80dffcafd3cc8cdac0f377b96a4d9f50bc6be454288aa171f631c69"
  },
  "current_binder": {
    "bytes": 43091,
    "sha256": "d88020d9b5df3eb0e351723aff3523697886b37c242201a09bc4ab698cbe6237",
    "git_blob": "16e2373d59241340e91e834f0ce4f032a85ec1a7"
  },
  "current_intake": {
    "bytes": 22111,
    "sha256": "a62bc92f6689e9d639f7ae2099e41b2683e9bc79b88dfcf30dc7c7567683d588",
    "git_blob": "9fe78f1cb215f2cd49a7f2212a253837fd0a3804"
  },
  "diagnostic_source": {
    "bytes": 62237,
    "sha256": "46d37bb96a9cbeb258989e797ebcf211685aec273e99ed5401106fd8dd1e3d89",
    "git_blob": "89d3ef6a522dab635091c7b801dc473c819ea3b9"
  },
  "request_binder": {
    "bytes": 11130,
    "sha256": "b5d9bfb8a4aa7e70d27cdcbb40fa893ad52a81667ab346aa27e48660fbdca76a",
    "git_blob": "5a8f95f319e6cb1dd35c1e361af67e56c1aaa566"
  },
  "exporter_controller": "91fbf45d8e46aef4e5ed9ddd9d9ed15abbc46210",
  "exporter_tree": "8555779df7a2ec24659863acb59ca5c0d1d70170",
  "exporter_run": 51784340129,
  "exporter_attempt": 1,
  "exporter_job": 160090867284,
  "original_primary": {
    "artifact_id": 17847969359,
    "bytes": 1805310559,
    "sha256": "40f90a45163729af60a8e5768d228fdac049f1979b90092cfd325ab416d727bc",
    "git_blob": "feba7689a9c88c1cd956b3b3645369768b24096c"
  },
  "workspace_archive": {
    "bytes": 1638528184,
    "sha256": "eef6621a81805b188078a4c2dd87774f56f393ac070d0cd237c605909c5ab891",
    "git_blob": "542f079ea4e2f24d09591ed96050313f2feed8c0"
  },
  "workspace_manifest": {
    "bytes": 9766784,
    "sha256": "3e02cc4f1221870dca021cee6e358f765b6c6644679ec415cca2eb62cded122b",
    "git_blob": "9c0715216d974ff405785128ffbddc5219c5f367"
  },
  "export_receipt": {
    "bytes": 9972,
    "sha256": "672cda12b5f95e73e7e08c40785159d88e09e896d0fcf343419714b2e9dfba1b",
    "git_blob": "1013fb952abae21169c665a2e3ee8513d4ab8117"
  },
  "primary_inventory": {
    "bytes": 407337,
    "sha256": "7f7622e9be6a7d073da216eb2e717affe04040e0ed264560bfc1fec0298f9e6d",
    "git_blob": "97b3f9771aee89b9b07a778c00623a1aa4d75543"
  },
  "external_retention": {
    "bytes": 848006,
    "sha256": "4f10d61a28419b52527ade144296805d6fc2d85ddeb0cbf6d132748df4fcdeeb",
    "git_blob": "79525a2fcad3ee1c8d472d603813241264ccb204"
  },
  "diagnostic_controller": "11674cc2d2bf05dae016174bdc73694001efba67",
  "diagnostic_tree": "be582a1855e2c072c2ae92bb58ee3c2e3390862f",
  "diagnostic_run": 51791910605,
  "diagnostic_attempt": 1,
  "diagnostic_job": 160114995132,
  "diagnostic_branch": "maintenance/subject-migration-source-failure-inspection-20261225",
  "diagnostic_artifact": {
    "id": 17850852292,
    "name": "source-failure-inspection-51784340129-1-51791910605-1",
    "bytes": 3365468153,
    "sha256": "ad284e7a7e23bcde11413d78902bfe9a25273edad49c59b253b881748e3a350f"
  },
  "diagnostic_terminal": {
    "bytes": 477211,
    "sha256": "715945e9044587696c2f5fb158225fea77fed37409d0206b8d1dac654260f1fc",
    "git_blob": "de97b893ba62a2fe6f00ec1e37985abb4513fc34"
  },
  "historical_op6": {
    "bytes": 10753,
    "sha256": "d147e357a57270ad9e8a76a71a3c396f2059a73abe0e7de1f8a388eed949aa12",
    "git_blob": "98074f52c6d52dc42fb5c423542bd0b1288c4588"
  },
  "historical_pins": {
    "caller_requests/history/receipt.json": {
      "bytes": 4281,
      "sha256": "fe8e151d6286a9793ef662cf784a2ff14842847558a381c353941aed142224ca",
      "git_blob": "9615a4c5da37bff4dea2100a236a3f6d5c841c39",
      "filesystem_mode": 384
    },
    "caller_requests/history/request.json": {
      "bytes": 2647,
      "sha256": "6a87842b95dc523ee84f3ca340a9ca4a0c6b0f058ee251baab616a4d08a18588",
      "git_blob": "af64a20fecc7967b70be464f2efd9d5f0858f888",
      "filesystem_mode": 384
    },
    "caller_requests/operational6/receipt.json": {
      "bytes": 4804,
      "sha256": "c789e2b5636882a6e158828c58be7e622da413324b4abf7ace2e0ef0a95e8c59",
      "git_blob": "c2d6046152d99b3988b3a6216b93cb0414906e46",
      "filesystem_mode": 384
    },
    "caller_requests/operational6/request.json": {
      "bytes": 699,
      "sha256": "c3a5c20c2c6e35a14c4942e9b7cc41635c3a088b2adfeeed491b5d9ffc460c80",
      "git_blob": "291d96124c155529d20cd1d5857ad21030806431",
      "filesystem_mode": 384
    },
    "caller_requests/recovery/receipt.json": {
      "bytes": 3507,
      "sha256": "87976dad27dfc52a0284408e762b31313d80cbc51a4ac09be8ca026d81e15460",
      "git_blob": "e7f6396fd93ae5fe66909be8c17c866f030b4837",
      "filesystem_mode": 384
    },
    "caller_requests/recovery/request.json": {
      "bytes": 2025,
      "sha256": "cb34444cc3d8d3ce72e94fdb5eff6238abccd4d124d8c7df28476326575566da",
      "git_blob": "6de0c33cd88a464292e3c3907d27836fe88d3e60",
      "filesystem_mode": 384
    },
    "caller_requests/restoration/request.json": {
      "bytes": 2279,
      "sha256": "080db949caf28da30908785c795ea79e8f018b365ae34ca38ce334cf1c98fa9f",
      "git_blob": "9e89095bdea90856ff196a4ba35519fcb1c52c0a",
      "filesystem_mode": 384
    },
    "caller_requests/review/receipt.json": {
      "bytes": 4071,
      "sha256": "df0122cd1383f00873759a31cb716933d35c3cf868a48e91d1884028462e3244",
      "git_blob": "411352f224b019f4173c4a466bad2943b5ed4681",
      "filesystem_mode": 384
    },
    "caller_requests/review/request.json": {
      "bytes": 2336,
      "sha256": "c1d351e5f74b9c54ad606ffa1483e2dd3cf3a5e2c603acf4ded81a1462d45f79",
      "git_blob": "557d715288178bd86897b8f80f10daabbbe9f199",
      "filesystem_mode": 384
    },
    "continuation_preparation_01/bootstrap/manifest.json": {
      "bytes": 37288,
      "sha256": "ec78579580d72c6bf4a9167dea38cf3771d3261f505a171e38e1c513d1f7bcd7",
      "git_blob": "47bc4e0964985c1ffbb29b57c7f73b66ef14d2c9",
      "filesystem_mode": 384
    },
    "continuation_preparation_01/bootstrap/receipt.json": {
      "bytes": 24825,
      "sha256": "1fe8d3543a8c5b92a7de314450e0f90c17548322b8ef5e082d3bfb57badbfe5e",
      "git_blob": "35f4023ee91fb67c6c112723636de025f11725a2",
      "filesystem_mode": 384
    },
    "continuation_preparation_01/controls/bind_actual_descriptors.py": {
      "bytes": 11092,
      "sha256": "24de180bd8d7aca902ad1305a9371fa08ae331810651d5180bddeff033599eab",
      "git_blob": "77723b9c1fef129a5cd933fcc2423f3d3a34675a",
      "filesystem_mode": 420
    },
    "continuation_preparation_01/controls/build_review_carrier.py": {
      "bytes": 96251,
      "sha256": "17fab61825cd9fc3d18603d403b2e7caf6b22a7e058a163ee0b31f52df5873f6",
      "git_blob": "d025ea9205aa7e5be0870f7d177f415772f808b0",
      "filesystem_mode": 420
    },
    "continuation_preparation_01/controls/intake_retained_source_wrapper.py": {
      "bytes": 24360,
      "sha256": "bfc0039d40c495a2f7db308923f7b043fd0252a20dc2b839df4a8bcb0a6b8bf8",
      "git_blob": "c074af114d2284857cbb3c52e55a509bba34de4d",
      "filesystem_mode": 420
    },
    "continuation_preparation_01/controls/recover_retained_source_inputs.py": {
      "bytes": 47999,
      "sha256": "42c71667de6c27031d2c4376af62da77a1dc8ba4fe32b4a6d15fec435278daf2",
      "git_blob": "c7772fee07cb58427739f04d491799bf714eda00",
      "filesystem_mode": 420
    },
    "continuation_preparation_01/inputs/review-carrier.template.json": {
      "bytes": 1738,
      "sha256": "7939bdee5aa130a7868cd766c636097ca40c11989947902b8f0383a18ada3861",
      "git_blob": "3b686514a1de33bed6f5bed5b34940f1e69812f5",
      "filesystem_mode": 420
    },
    "current_history_hydration_01/current-history-hydration-receipt.json": {
      "bytes": 413005,
      "sha256": "3c9f16c2dc0239457a6546008d21582d2010b42466921238c66822b59bbf8af2",
      "git_blob": "298110dedb24bc64d11c0c009e3715daeddbd8d6",
      "filesystem_mode": 384
    },
    "intake/receipt.json": {
      "bytes": 3270,
      "sha256": "d0313531406e6155d20ea47d131512d6fdfd738ddc62849e8cec52367ad77e72",
      "git_blob": "7fd39853c4e49f2ca078092ccc46bac7b1fa7f04",
      "filesystem_mode": 384
    },
    "intake/request.json": {
      "bytes": 861,
      "sha256": "c1f4b4417c20be25635794aff73a299e66f13f67257dfa3e6dfd7cf35cc5eeb3",
      "git_blob": "a2e65083fd187cdfbd778f584214d5072788d94e",
      "filesystem_mode": 384
    },
    "intake/source-workspace/extracted-members.json": {
      "bytes": 10609,
      "sha256": "038247b124d31377782020fefc9061c2fc6e60a2e4208986cc66196a3fba0aaa",
      "git_blob": "60f803e191871f39cddc665a6b599ae99badaf53",
      "filesystem_mode": 384
    },
    "intake/source-workspace/provider-artifact.json": {
      "bytes": 768,
      "sha256": "1cde628987c881ec32138414ffa5dfd17ed52a9393caffae9d7a1e6781e3d452",
      "git_blob": "d24feb840f7087374647c478fae46b12b63245a9",
      "filesystem_mode": 384
    },
    "intake/source-workspace/provider-job.json": {
      "bytes": 3774,
      "sha256": "d12cec7521a4ad064a38d8839bf2a025705d68704f6d5f26c2ed8a37b9dc7e2e",
      "git_blob": "9168837f94e02b4e2ee6b1df3bbc89c1f2695333",
      "filesystem_mode": 384
    },
    "intake/source-workspace/provider-jobs.json": {
      "bytes": 3801,
      "sha256": "9f25075aaa826ed6d667d96077f2b357c77b2c774f96350b1ca77a09640152a3",
      "git_blob": "206d17a849c1fefcb13c41823753ec73007d9c09",
      "filesystem_mode": 384
    },
    "intake/source-workspace/provider-run.json": {
      "bytes": 12576,
      "sha256": "cd514b1ae44571175ec89f9315f5b4bc206b5c1ee8122582f42207e9bf86be6f",
      "git_blob": "54c4c919819f6c9302a135fec779e93d8a0ba36d",
      "filesystem_mode": 384
    },
    "phases/actual-source-component-review-carrier.json": {
      "bytes": 1847,
      "sha256": "346e7b8ed3fa744ce34a2874203c145c07c4e72199696a37b06c72259af1ea3b",
      "git_blob": "f38dc877e58e3e9199f1a49be59bbec3d8cbe725",
      "filesystem_mode": 384
    },
    "phases/actual-source-component-review-carrier.log": {
      "bytes": 234,
      "sha256": "115984fc2140d006c83b1a175beb2e39f8569775704279fe79f19bef72f0a368",
      "git_blob": "86b9175db1c01a6bc64f8ba6152b6828e5f4bcf8",
      "filesystem_mode": 420
    },
    "restoration/observations/source-check.json": {
      "bytes": 2063,
      "sha256": "7e7044a870abe6b04ec93f854b07ef98d17f50639528f38f75734a3e6be2813c",
      "git_blob": "7fccbc6459891a84d150ee38746cc039d8cacf1a",
      "filesystem_mode": 384
    },
    "restoration/original/export-receipt.json": {
      "bytes": 10003,
      "sha256": "63e78480464ae1f7f106640e0cda721f22dcaea8931ead6be3714ddff43da965",
      "git_blob": "854d8d5f8c56aac0e780c582208c305731ca7c06",
      "filesystem_mode": 384
    },
    "restoration/original/provider-custody.json": {
      "bytes": 46207,
      "sha256": "752a4ed5f41fb7a1fb116f9be7173366d974b7f6edb2c28a6485ff270a70dc84",
      "git_blob": "f3aa1e35b997c74cead5a4e4f9b22dc9f266a974",
      "filesystem_mode": 384
    },
    "restoration/original/workspace-members.json": {
      "bytes": 9735236,
      "sha256": "283586caf2b2660d5cd935df56c0e9e1a058b47d057a9e8be3dddbabb5edf5bd",
      "git_blob": "6bfb898ab94f7d5be5d85d37211068e7ee951af1",
      "filesystem_mode": 384
    },
    "restoration/request.json": {
      "bytes": 4860,
      "sha256": "0f1986912b4db4dc733c777d09889b9b31ab4b3187dbd90ce7c675651aaa883d",
      "git_blob": "0900e8edcc007f8104595313eb8e045c22ffe3f1",
      "filesystem_mode": 384
    },
    "restoration/restoration-receipt.json": {
      "bytes": 27599,
      "sha256": "4976a5ff52711a3aedbe2305246d75b05d5f59e0ec723fb8089bea7d575faac7",
      "git_blob": "a4ce7e9f0101cbe7ea56481c53bb8a8df127bd46",
      "filesystem_mode": 384
    },
    "retained_source_recovery/receipt.json": {
      "bytes": 58187,
      "sha256": "2663fa5ac47c1d673b119ac7e2dcfc3bd4321c83dbe8be2da8416e15c71c9f29",
      "git_blob": "1859d603266b71445f94daff31e41b834f4bc42f",
      "filesystem_mode": 384
    },
    "retained_source_wrapper_intake/receipt.json": {
      "bytes": 5816,
      "sha256": "bf3a0570afdb62017f76ad0402612f6229ed7295a4e69ed36c3f5473e0533524",
      "git_blob": "3b46cdbfe150ae63417f8c15fef2ae3c82b9041f",
      "filesystem_mode": 384
    },
    "review_carrier/failure.json": {
      "bytes": 1678,
      "sha256": "71ec7b9f0403da256a47f41abdae66ff0a9b2a0147b63c0ba5afa2cb5599315f",
      "git_blob": "0ffb48bdea12cc638cecaa84d19079bf2bb2d773",
      "filesystem_mode": 384
    },
    "workspace_restoration_bindings/binding-receipt.json": {
      "bytes": 13637,
      "sha256": "4d8eed42c6dc8c5f0f8a64550934be37f068fb93fb7e9014b947e85aeb16038c",
      "git_blob": "787790e2c8f33f96dc567769d21422148ff0c659",
      "filesystem_mode": 384
    },
    "workspace_restoration_bindings/derived-provider-custody.json": {
      "bytes": 46207,
      "sha256": "752a4ed5f41fb7a1fb116f9be7173366d974b7f6edb2c28a6485ff270a70dc84",
      "git_blob": "f3aa1e35b997c74cead5a4e4f9b22dc9f266a974",
      "filesystem_mode": 384
    },
    "workspace_restoration_bindings/original-export-receipt.json": {
      "bytes": 10003,
      "sha256": "63e78480464ae1f7f106640e0cda721f22dcaea8931ead6be3714ddff43da965",
      "git_blob": "854d8d5f8c56aac0e780c582208c305731ca7c06",
      "filesystem_mode": 384
    },
    "workspace_restoration_bindings/restorer-request.json": {
      "bytes": 4860,
      "sha256": "0f1986912b4db4dc733c777d09889b9b31ab4b3187dbd90ce7c675651aaa883d",
      "git_blob": "0900e8edcc007f8104595313eb8e045c22ffe3f1",
      "filesystem_mode": 384
    },
    "workspace_restoration_bindings/root-request.json": {
      "bytes": 2279,
      "sha256": "080db949caf28da30908785c795ea79e8f018b365ae34ca38ce334cf1c98fa9f",
      "git_blob": "9e89095bdea90856ff196a4ba35519fcb1c52c0a",
      "filesystem_mode": 384
    }
  }
}''')
WORK = EXTERNAL / 'continuation_preparation_01'
BOOTSTRAP = WORK / 'bootstrap/receipt.json'
REVIEW_CALLER = EXTERNAL / 'caller_requests/retained-export-review'
REVIEW_TEMPLATE = WORK / 'inputs/retained-export-review-carrier.template.json'
REQUEST_BINDER = WORK / 'controls/bind_retained_export_review_request.py'

WORK_SECONDS = 570
CLEANUP_SECONDS = 20
MAX_METADATA = 32 * 1024**2
MAX_EMBEDDED_FILE = 16 * 1024**2
MAX_EMBEDDED_BYTES = 96 * 1024**2
MAX_CARRIER_BYTES = 160 * 1024**2
MAX_STDOUT_BYTES = 6 * 1024**2
MAX_TREE_FILES = 10000
MAX_COLLECTION_BYTES = 2 * 1024**3
FRAME_CHARS = 16384
FRAME_PREFIX = 'P196_REVIEW_CARRIER_V1'
HEX40 = re.compile(r'[0-9a-f]{40}\Z')
HEX64 = re.compile(r'[0-9a-f]{64}\Z')
WATCHED = {}
REFERENCED_LARGE = {}
TREES = {}
RECORDS = {}
BODIES = {}
CUSTODY = []
TOTAL_BODY_BYTES = 0
OWNED_OUTPUT = None
OUTPUT_SEQUENCE = 0
STARTED = None
CANONICAL_BEFORE = None

def need(condition, message):
    if not condition:
        raise RuntimeError(message)


def identity(raw):
    return {'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()}


def stamp(info):
    return (info.st_dev, info.st_ino, info.st_size, info.st_mtime_ns,
            info.st_ctime_ns, stat.S_IMODE(info.st_mode))


def read(path, mode=None):
    need(path.is_absolute() and path.resolve(strict=True) == path, 'Redirected input: ' + str(path))
    fd = os.open(path, os.O_RDONLY | getattr(os, 'O_NOFOLLOW', 0))
    try:
        before = os.fstat(fd)
        need(stat.S_ISREG(before.st_mode), 'Nonregular input: ' + str(path))
        if mode is not None:
            need(stat.S_IMODE(before.st_mode) == mode, 'Input mode differs: ' + str(path))
        with os.fdopen(fd, 'rb', closefd=False) as stream:
            raw = stream.read()
        need(len(raw) == before.st_size and stamp(os.fstat(fd)) == stamp(before)
             and stamp(path.lstat()) == stamp(before), 'Input changed during read: ' + str(path))
        return raw, stat.S_IMODE(before.st_mode)
    finally:
        os.close(fd)


def descriptor(path):
    need(path.is_absolute() and path.resolve(strict=True) == path, 'Redirected artifact: ' + str(path))
    fd = os.open(path, os.O_RDONLY | getattr(os, 'O_NOFOLLOW', 0))
    try:
        before = os.fstat(fd)
        need(stat.S_ISREG(before.st_mode), 'Nonregular artifact: ' + str(path))
        sha256 = hashlib.sha256()
        git_blob = hashlib.sha1(b'blob ' + str(before.st_size).encode() + b'\0')
        count = 0
        with os.fdopen(fd, 'rb', closefd=False) as stream:
            for chunk in iter(lambda: stream.read(1024 * 1024), b''):
                count += len(chunk)
                sha256.update(chunk)
                git_blob.update(chunk)
        need(count == before.st_size and stamp(os.fstat(fd)) == stamp(before)
             and stamp(path.lstat()) == stamp(before), 'Artifact changed during read: ' + str(path))
        return {'path': str(path), 'bytes': count, 'sha256': sha256.hexdigest(),
                'git_blob': git_blob.hexdigest(), 'filesystem_mode': stat.S_IMODE(before.st_mode)}
    finally:
        os.close(fd)


def strict(raw):
    def unique(pairs):
        result = {}
        for key, value in pairs:
            need(key not in result, 'Duplicate JSON key')
            result[key] = value
        return result
    def invalid(value):
        raise ValueError('Nonfinite JSON constant: ' + value)
    return json.loads(raw, object_pairs_hook=unique, parse_constant=invalid)


def files_under(root):
    need(root.resolve(strict=True) == root and root.is_dir() and not root.is_symlink(),
         'Prepared output root is absent or redirected: ' + str(root))
    records = []
    for current, directories, files in os.walk(root, followlinks=False):
        parent = Path(current)
        need(parent.resolve(strict=True) == parent, 'Prepared directory redirected')
        for name in directories:
            path = parent / name
            need(not path.is_symlink() and path.is_dir() and path.resolve(strict=True) == path,
                 'Prepared output contains a redirected directory')
        for name in sorted(files):
            records.append(descriptor(parent / name))
    return sorted(records, key=lambda record: record['path'])



def exact(value, expected, label):
    need(type(value) is type(expected) and value == expected, 'Typed binding differs: ' + label)

def fields(value, expected, label):
    need(type(value) is dict, 'Object required: ' + label)
    for key, wanted in expected.items():
        exact(value.get(key), wanted, label + '.' + key)

def pin(value):
    need(type(value) is dict and type(value.get('bytes')) is int and value['bytes'] >= 0
         and type(value.get('sha256')) is str and HEX64.fullmatch(value['sha256']),
         'Invalid byte/SHA256 binding')
    blob = value.get('git_blob', value.get('blob'))
    need(type(blob) is str and HEX40.fullmatch(blob), 'Invalid Git blob binding')
    if 'git_blob' in value and 'blob' in value:
        exact(value['git_blob'], value['blob'], 'two Git blob spellings')
    return {'bytes': value['bytes'], 'sha256': value['sha256'], 'git_blob': blob}

def path_value(value):
    need(type(value) is str and '\0' not in value, 'Invalid absolute input path')
    path = Path(value)
    need(path.is_absolute() and str(path) == value and '..' not in path.parts,
         'Noncanonical absolute input path')
    return path

def relative(value):
    need(type(value) is str and value and '\0' not in value and '\\' not in value,
         'Invalid relative member path')
    name = PurePosixPath(value)
    need(not name.is_absolute() and '..' not in name.parts and '.' not in name.parts
         and name.as_posix() == value, 'Unsafe relative member path')
    return name

def encoded(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(',', ':'), allow_nan=False) + '\n').encode('utf-8')

def allowed(path):
    need((path.is_relative_to(R) or path.is_relative_to(EXTERNAL))
         and not path.is_relative_to(OUT), 'Input is outside the two fixed custody namespaces')
    need(path.resolve(strict=True) == path, 'Input ancestry is redirected')

def remember(row):
    path = path_value(row['path'])
    allowed(path)
    need(set(row) == {'path', 'bytes', 'sha256', 'git_blob', 'filesystem_mode'}
         and type(row['filesystem_mode']) is int and 0 <= row['filesystem_mode'] <= 0o777,
         'Complete descriptor shape differs')
    now = path.lstat()
    need(stat.S_ISREG(now.st_mode) and now.st_size == row['bytes']
         and stat.S_IMODE(now.st_mode) == row['filesystem_mode'], 'Observed file metadata differs')
    state = stamp(now)
    if str(path) in WATCHED:
        need(WATCHED[str(path)] == (row, state), 'Previously held input changed')
    else:
        WATCHED[str(path)] = (dict(row), state)
    return row

def observe(path, expected=None, maximum=MAX_METADATA, mode=None):
    allowed(path)
    before = path.lstat()
    need(stat.S_ISREG(before.st_mode) and 0 <= before.st_size <= maximum,
         'Input exceeds the declared size bound: ' + str(path))
    row = descriptor(path)
    if expected is not None:
        need(pin(row) == pin(expected), 'Exact input identity differs: ' + str(path))
        if 'path' in expected:
            exact(str(path), expected['path'], 'input path')
        if 'filesystem_mode' in expected:
            exact(row['filesystem_mode'], expected['filesystem_mode'], 'input mode')
    if mode is not None:
        exact(row['filesystem_mode'], mode, 'fixed input mode')
    need(stamp(before) == stamp(path.lstat()), 'Input changed during observation')
    return remember(row)

def contents(row):
    path = path_value(row['path'])
    raw, mode = read(path, row['filesystem_mode'])
    need(identity(raw) == pin(row) and mode == row['filesystem_mode'],
         'Complete source body differs: ' + str(path))
    remember(row)
    return raw

def embed(row, role):
    global TOTAL_BODY_BYTES
    name = row['path']
    need(row['bytes'] <= MAX_EMBEDDED_FILE, 'Required review body exceeds its exact single-file bound: ' + name)
    if name in RECORDS:
        need(RECORDS[name]['descriptor'] == row, 'A review path acquired a second identity')
        if role not in RECORDS[name]['roles']:
            RECORDS[name]['roles'].append(role)
        return
    key = row['sha256'] + ':' + row['git_blob'] + ':' + str(row['bytes'])
    if key not in BODIES:
        need(TOTAL_BODY_BYTES + row['bytes'] <= MAX_EMBEDDED_BYTES, 'Complete review bodies exceed aggregate bound')
        raw = contents(row)
        try:
            text = raw.decode('utf-8', errors='strict')
            need(text.encode('utf-8') == raw, 'UTF8 round trip differs')
            body = {'encoding': 'utf-8', 'complete_utf8': text}
        except UnicodeDecodeError:
            body = {'encoding': 'base64', 'complete_base64': base64.b64encode(raw).decode('ascii')}
        BODIES[key] = {'identity': pin(row), **body}
        TOTAL_BODY_BYTES += len(raw)
    RECORDS[name] = {'descriptor': dict(row), 'body_key': key,
                     'complete_body_available_in_carrier': True, 'roles': [role]}

def json_input(path, expected=None, mode=None, role=None):
    row = observe(path, expected, MAX_METADATA, mode)
    raw = contents(row)
    value = strict(raw)
    if role is not None:
        embed(row, role)
    return value, row



def bounded_tree(root):
    allowed(root)
    need(root.is_dir() and not root.is_symlink(), 'Expected input directory is absent')
    names, total, directories_seen = [], 0, 0
    for current, directories, files in os.walk(root, followlinks=False):
        parent = Path(current)
        need(parent.resolve(strict=True) == parent, 'Input directory redirected')
        directories_seen += 1
        need(directories_seen <= MAX_TREE_FILES, 'Too many input directories')
        for name in directories:
            path = parent / name
            need(path.resolve(strict=True) == path and path.is_dir() and not path.is_symlink(),
                 'Input contains a redirected directory')
        for name in files:
            path = parent / name
            value = path.lstat()
            need(stat.S_ISREG(value.st_mode) and not path.is_symlink(), 'Input contains a nonregular file')
            total += value.st_size
            names.append(str(path))
            need(len(names) <= MAX_TREE_FILES and total <= MAX_COLLECTION_BYTES,
                 'Bounded prepared-output enumeration exceeded its limit')
    rows = files_under(root)
    need(sorted(names) == [row['path'] for row in rows], 'Prepared tree changed during enumeration')
    for row in rows:
        remember(row)
    TREES[str(root)] = sorted(names)
    return rows

def guard_inputs():
    for name, (row, previous) in WATCHED.items():
        path = path_value(name)
        allowed(path)
        need(stamp(path.lstat()) == previous, 'Held input changed: ' + name)
    for name, previous in TREES.items():
        root = Path(name)
        current = []
        for directory, subdirectories, files in os.walk(root, followlinks=False):
            parent = Path(directory)
            need(parent.resolve(strict=True) == parent, 'Held tree ancestry changed')
            for entry in subdirectories:
                path = parent / entry
                need(path.resolve(strict=True) == path and path.is_dir() and not path.is_symlink(),
                     'Held directory changed')
            for entry in files:
                path = parent / entry
                need(path.is_file() and not path.is_symlink(), 'Held regular file changed')
                current.append(str(path))
        need(sorted(current) == previous, 'Held prepared-output membership changed')

def canonical_snapshot():
    result = {}
    for name, path, maximum in (
            ('head', TARGET / '.git/HEAD', 4096),
            ('index', TARGET / '.git/index', 32 * 1024**2),
            ('map', TARGET / MAP, 64 * 1024**2)):
        result[name] = pin(observe(path, maximum=maximum))
    need(result['map'] == MAP_PIN, 'Current canonical map differs from the source960 cut')
    refs = TARGET / '.git/refs'
    if refs.exists():
        result['refs'] = bounded_tree(refs)
    else:
        need(not refs.is_symlink(), 'Missing refs path is redirected')
        result['refs'] = None
    packed = TARGET / '.git/packed-refs'
    result['packed_refs'] = observe(packed, maximum=4 * 1024**2) if packed.exists() else None
    need(not packed.is_symlink(), 'Packed refs path is redirected')
    need(not (TARGET / '.git/index.lock').exists()
         and not (TARGET / '.git/index.lock').is_symlink(), 'Canonical index is being changed')
    return result

def output_guard():
    need(OWNED_OUTPUT is not None and OUT.resolve(strict=True) == OUT
         and not OUT.is_symlink() and OUT.is_dir()
         and (OUT.lstat().st_dev, OUT.lstat().st_ino) == OWNED_OUTPUT,
         'Lost ownership of the fixed fresh output directory')

def put(name, raw):
    global OUTPUT_SEQUENCE
    need(type(name) is str and Path(name).name == name and name not in {'.', '..'}, 'Unsafe output filename')
    output_guard()
    OUTPUT_SEQUENCE += 1
    temporary = OUT / (name + '.pending-' + str(OUTPUT_SEQUENCE))
    destination = OUT / name
    fd = os.open(temporary, os.O_WRONLY | os.O_CREAT | os.O_EXCL | getattr(os, 'O_NOFOLLOW', 0), 0o600)
    inode = os.fstat(fd)
    try:
        with os.fdopen(fd, 'wb', closefd=False) as stream:
            stream.write(raw)
            stream.flush()
            os.fchmod(fd, 0o600)
            os.fsync(fd)
        output_guard()
        need(stamp(os.fstat(fd)) == stamp(temporary.lstat()), 'Output temporary file changed')
        os.link(temporary, destination, follow_symlinks=False)
        need((destination.lstat().st_dev, destination.lstat().st_ino) == (inode.st_dev, inode.st_ino),
             'New output publication differs')
        temporary.unlink()
    finally:
        os.close(fd)
    result = descriptor(destination)
    need(pin(result) == identity(raw) and result['filesystem_mode'] == 0o600, 'Output readback differs')
    return result

def same_descriptor(expected, actual):
    need(pin(expected) == pin(actual), 'Descriptor identities differ')
    if 'path' in expected:
        exact(expected['path'], actual['path'], 'descriptor path')
    if 'filesystem_mode' in expected:
        exact(expected['filesystem_mode'], actual['filesystem_mode'], 'descriptor mode')

def current_guard_fields(context):
    return {name: context[name] for name in ('head', 'index', 'map')}

def add_custody(row, role, archive=None):
    entry = {'descriptor': dict(row), 'complete_body_embedded': False, 'qualification': role}
    if archive is not None:
        entry['original_archive'] = archive
    CUSTODY.append(entry)



def current_execution():
    result = {'repository': 'taco-jpg/p196-algorithm',
              'controller_commit': os.environ.get('GITHUB_SHA'),
              'ref': os.environ.get('GITHUB_REF'), 'job': os.environ.get('GITHUB_JOB')}
    for key, variable in (('run_id', 'GITHUB_RUN_ID'), ('run_attempt', 'GITHUB_RUN_ATTEMPT')):
        value = os.environ.get(variable, '')
        need(type(value) is str and value.isascii() and value.isdigit() and int(value) > 0,
             'Actual positive execution identity required: ' + variable)
        result[key] = int(value)
    return result


def bootstrap_context(request, request_row):
    bootstrap, bootstrap_row = json_input(BOOTSTRAP, request['bootstrap_receipt'], 0o600,
        'complete current agent:189 bootstrap receipt; not original91fb execution evidence')
    fields(bootstrap, {'schema': 'p196.continuation-bootstrap-receipt.v1',
        'status': 'passed', 'executed': True, 'execution_owner': 'agent:189',
        'controller_commit': os.environ['GITHUB_SHA'], 'canonical_writes': 0,
        'native_runs': 0, 'remote_ref_writes': 0, 'controller_request_self_reference': False},
        'current bootstrap')
    manifest, manifest_row = json_input(WORK / 'bootstrap/manifest.json',
        bootstrap['manifest'], 0o600, 'complete current controller-bound bootstrap manifest')
    fields(manifest, {'schema': 'p196.continuation-bootstrap.v1',
        'execution_owner': 'agent:189',
        'controller_binding': 'OBSERVED_GITHUB_SHA_OF_THIS_EXACT_CHECKOUT'}, 'bootstrap manifest')
    need(type(manifest['files']) is list and type(bootstrap['installed']) is list,
         'Complete bootstrap installation arrays required')
    declared, declared_modes, installed = {}, {}, {}
    for item in manifest['files']:
        name = str(EXTERNAL / relative(item['destination']))
        need(name not in declared and type(item['mode']) is int and item['mode'] in (0o644, 0o755),
             'Bootstrap declaration repeats a path or changes its supported mode')
        declared[name] = pin(item['identity'])
        declared_modes[name] = item['mode']
    for item in bootstrap['installed']:
        name = str(path_value(item['path']))
        need(name not in installed and name in declared
             and item['mode'] == oct(declared_modes[name]),
             'Bootstrap installation repeats a path or changes its declared mode')
        installed[name] = pin(item)
    exact(declared, installed, 'complete declared versus installed controls')
    sources = {
        SELF: request['self_source'],
        REQUEST_BINDER: CURRENT_ROUTE['request_binder'],
        WORK / 'controls/bind_retained_export_restoration.py': CURRENT_ROUTE['current_binder'],
        WORK / 'controls/intake_export_diagnostic.py': CURRENT_ROUTE['current_intake'],
        WORK / 'controls/restore_workspace.py': RESTORER_PIN,
        WORK / 'controls/inspect_retained_export_contract.py': CURRENT_ROUTE['diagnostic_source']}
    for path, wanted in sources.items():
        need(str(path) in installed, 'Required current source alias is not bootstrap-installed')
        exact(installed[str(path)], pin(wanted), 'current source alias pin')
        row = observe(path, pin(wanted), mode=0o644)
        embed(row, 'complete exact current-route control; this carrier imports or invokes none of its code')
    need(str(REVIEW_TEMPLATE) in installed, 'Distinct current review template is not installed')
    template, template_row = json_input(REVIEW_TEMPLATE, installed[str(REVIEW_TEMPLATE)], 0o644,
        'complete unbound current carrier request template')
    caller, caller_row = json_input(REVIEW_CALLER / 'receipt.json', mode=0o600,
        role='complete actual review-only descriptor binding receipt')
    fields(caller, {'schema': 'p196.source-restoration.actual-descriptor-binding.v1',
        'status': 'BOUND_NOT_EXECUTED', 'executed': True, 'kind': 'retained-export-review',
        'controller_commit': os.environ['GITHUB_SHA'], 'complete_template_inverse_equal': True,
        'consumer_invocations': 0, 'canonical_writes': 0, 'native_runs': 0,
        'artifact_acquisitions': 0, 'remote_ref_writes': 0,
        'actual_independent_component_acceptance': None, 'main_publication': None}, 'current request binder')
    same_descriptor(caller['self_source'], {'path': str(REQUEST_BINDER), **CURRENT_ROUTE['request_binder']})
    same_descriptor(caller['original_template'], template_row)
    same_descriptor(caller['actual_request'], request_row)
    expected_fields = ['restoration_receipt', 'binding_receipt', 'intake_receipt',
                       'operational6_receipt', 'bootstrap_receipt']
    exact(caller['changed_descriptors'], expected_fields, 'only five runtime descriptor fields')
    need(set(template) == set(request), 'Original template and actual request field sets differ')
    inverse = strict(contents(request_row))
    for name in expected_fields:
        need(type(template[name]) is dict
             and all(template[name].get(field) is None for field in
                     ('bytes', 'sha256', 'git_blob', 'filesystem_mode')),
             'A future runtime descriptor was bound in the source template')
        exact(template[name]['path'], request[name]['path'], 'unchanged runtime descriptor locator')
        inverse[name] = template[name]
    exact(inverse, template, 'actual request complete template inverse')
    original_template = observe(REVIEW_CALLER / 'original-template.json', pin(template_row), mode=0o600)
    embed(original_template, 'byte-exact template retained by the current descriptor binder')
    return {'receipt': bootstrap_row, 'manifest': manifest_row,
            'request_binding': caller_row, 'template': template_row,
            'execution': current_execution(), 'execution_owner': 'agent:189'}


def workspace_lookup(manifest, exported, count, label):
    fields(manifest, {'schema': 'p196.actual-source-preparation-workspace-files.v1',
        'root': str(R), 'original_raw_index_identity_claimed': False}, label)
    rows = manifest['files']
    need(type(rows) is list and type(manifest['member_count']) is int
         and type(exported['member_count']) is int
         and len(rows) == manifest['member_count'] == exported['member_count'] == count,
         label + ' exact member count differs')
    lookup, total = {}, 0
    for row in rows:
        name = relative(row['path']).as_posix()
        need(name not in lookup and row['kind'] in {'file', 'directory', 'symlink'}
             and type(row['mode']) is int and 0 <= row['mode'] <= 0o777
             and type(row['mtime_ns']) is int and row['mtime_ns'] >= 0,
             label + ' repeated or malformed member')
        keys = {'path', 'mode', 'mtime_ns', 'kind'}
        if row['kind'] != 'directory':
            keys.add('identity')
            pin(row['identity'])
        if row['kind'] == 'file':
            total += row['identity']['bytes']
            need(row['mode'] & 0o400, label + ' unreadable regular member')
        elif row['kind'] == 'directory':
            need(row['mode'] & 0o500 == 0o500, label + ' inaccessible directory')
        else:
            keys.add('target')
            need(row['mode'] == 0o777 and type(row['target']) is str and row['target']
                 and '\0' not in row['target'] and len(row['target'].encode('utf-8')) <= 4096
                 and identity(row['target'].encode('utf-8')) == pin(row['identity']),
                 label + ' invalid symbolic-link metadata')
        need(set(row) == keys, label + ' member metadata shape differs')
        lookup[name] = row
    exact([row['path'] for row in rows], sorted(lookup), label + ' member order')
    for name in lookup:
        parent = PurePosixPath(name).parent
        need(parent == PurePosixPath('.') or
             (str(parent) in lookup and lookup[str(parent)]['kind'] == 'directory'),
             label + ' missing or redirected parent member')
    need(type(manifest['regular_file_bytes']) is int
         and type(exported['regular_file_bytes']) is int
         and total == manifest['regular_file_bytes'] == exported['regular_file_bytes'],
         label + ' exact regular-file byte count differs')
    need(manifest['new_materializer_index'] == lookup['final_union/.git/index']
         and pin(lookup['final_union/.git/index']['identity']) == CANONICAL_BEFORE['index'],
         label + ' preserved new-materializer index differs')
    return lookup


def retained_large(value, expected, role):
    path = path_value(value['path'])
    allowed(path)
    exact(pin(value), pin(expected), role + ' identity')
    info = path.lstat()
    need(stat.S_ISREG(info.st_mode) and info.st_size == value['bytes']
         and stat.S_IMODE(info.st_mode) == 0o600,
         role + ' stable regular custody or mode differs')
    REFERENCED_LARGE[str(path)] = stamp(info)
    row = {'path': str(path), **pin(value), 'filesystem_mode': 0o600}
    add_custody(row, role + '; identity is bound by completed intake/restoration, not freshly rehashed or embedded by this carrier.')
    return row


def restored_context(request):
    restoration, restoration_row = json_input(RESTORATION, request['restoration_receipt'], 0o600,
        'actual current restoration of the original91fb workspace; not an original producer receipt')
    fields(restoration, {
        'schema': 'p196.new-source-preparation-workspace-restoration.v1',
        'status': 'NEW_SOURCE_PREPARATION_WORKSPACE_RESTORED_NOT_ACCEPTED',
        'executed': True, 'root': str(R), 'head': HEAD,
        'source_tree': TREE, 'map_git_blob': MAP_PIN['git_blob'],
        'tracked_entries': 19091, 'native_inputs': 7665,
        'new_workspace_created': True, 'component_applications': 0,
        'artifact_downloads': 0, 'git_fetches': 0, 'index_regenerations': 0,
        'native_verification': 'not-run', 'final_acceptance': False,
        'remote_ref_writes': 0, 'main_updated': False,
        'old_dd7_index_identity_claimed': False, 'historical_receipts_recreated': False,
        'complete_members_types_modes_bytes_verified': True,
        'new_materializer_index_restored_byte_identically': True,
        'original_receipts_preserved_byte_identically': True,
        'prepared_component_outcomes_retained_without_reexecution': True,
        'partial_or_failed_producer_phases_not_relabelled': True,
        'archive_members_restored': 26438, 'expected_members': 26438,
        'regular_bytes_restored': 2701937810, 'expected_regular_bytes': 2701937810,
        'source_only': True, 'component_application': None, 'native_acceptance': None,
        'main_publication': None}, 'current restoration')
    exact(restoration['restorer_source'], RESTORER_PIN, 'unchanged restorer source')
    materialization, materialization_row = json_input(MATERIALIZATION, MATERIALIZATION_PIN,
        role='complete original source960 materialization receipt, unchanged across both restorations')
    fields(materialization, {
        'schema': 'p196.genuine-source-artifact-materialization-receipt.v1',
        'executed': True, 'status': 'passed', 'source_tree': TREE,
        'source_spec_git_blob': SPEC, 'map_git_blob': MAP_PIN['git_blob'],
        'tracked_entries': 19091, 'native_inputs': 7665,
        'old_raw_index_restored': False, 'actual_native_runs': 0}, 'original materializer')
    same_descriptor(restoration['retained_materializer_receipt'], materialization_row)
    exact(restoration['source_guards'], materialization['final_source_guards'], 'restored original guards')
    for name, value in current_guard_fields(CANONICAL_BEFORE).items():
        exact(value, materialization['final_source_guards'][name], 'current source guard ' + name)
    request_path = path_value(restoration['request']['path'])
    exact(str(request_path), str(BINDING.parent / 'restorer-request.json'), 'current restorer request path')
    restore_request, restore_request_row = json_input(request_path, restoration['request'], 0o600,
        'actual request consumed by unchanged4dead for the retained original91fb export')
    fields(restore_request, {'schema': 'p196.new-source-preparation-workspace-restoration.request.v1',
                            'repository': 'taco-jpg/p196-algorithm'}, 'restorer request')
    need(set(restore_request) == {'schema', 'repository', 'restorer_source', 'helper_sources',
                                 'files', 'provider_fields'}, 'Exact unchanged4dead request shape differs')
    exact(pin(restore_request['restorer_source']), RESTORER_PIN, 'request restorer')
    exact(restore_request['restorer_source']['path'], str(WORK / 'controls/restore_workspace.py'),
          'current unchanged restorer alias')
    source_row = observe(path_value(restore_request['restorer_source']['path']),
                         restore_request['restorer_source'], mode=0o644)
    embed(source_row, 'complete unchanged restoration control')
    files = restore_request['files']
    need(set(files) == {'archive', 'manifest', 'export_receipt', 'provider_custody'},
         'Current restoration input roles differ')
    for role, expected in (('archive', CURRENT_ROUTE['workspace_archive']),
                           ('manifest', CURRENT_ROUTE['workspace_manifest']),
                           ('export_receipt', CURRENT_ROUTE['export_receipt'])):
        exact(pin(files[role]), expected, 'original91fb ' + role)
    same_descriptor(restoration['source_archive'], files['archive'])
    same_descriptor(restoration['source_manifest'], files['manifest'])
    manifest, manifest_row = json_input(path_value(files['manifest']['path']), files['manifest'], 0o600,
        'complete original91fb workspace member manifest')
    exported, export_row = json_input(path_value(files['export_receipt']['path']), files['export_receipt'], 0o600,
        'complete original successful export-step receipt inside the failed91fb run')
    derived, derived_row = json_input(path_value(files['provider_custody']['path']), files['provider_custody'], 0o600,
        'new explicitly derived failed-parent provider custody; never an original79673 receipt')
    exact(files['provider_custody']['path'], str(BINDING.parent / 'derived-provider-custody.json'),
          'current derived custody locator')
    fields(exported, {'schema': 'p196.source-preparation-workspace-export.v1',
        'status': 'SOURCE_WORKSPACE_RETAINED_NOT_ACCEPTED', 'executed': True,
        'source_root': str(R), 'controller_commit': CURRENT_ROUTE['exporter_controller'],
        'run_id': str(CURRENT_ROUTE['exporter_run']), 'run_attempt': '1',
        'all_archived_members_verified': True, 'native_verification': 'not-run',
        'final_acceptance': False, 'canonical_applications': 0, 'main_updated': False,
        'original_historical_receipts_recreated': False, 'regular_file_bytes': 2701937810},
        'original91fb exporter')
    same_descriptor(exported['archive'], {**files['archive'], 'path': 'source-preparation-workspace.tar.gz'})
    same_descriptor(exported['manifest'], {**manifest_row, 'path': 'workspace-members.json'})
    guards = exported['process_guards']
    need(type(guards) is list and [row['stage'] for row in guards] == ['before_inventory', 'before_sealing']
         and all(row['live_root_processes'] == [] and row['unreadable_live_processes'] == []
                 and type(row['processes_signalled_or_killed']) is int
                 and row['processes_signalled_or_killed'] == 0 for row in guards),
         'Original91fb exporter writer gates did not pass')
    lookup = workspace_lookup(manifest, exported, 26438, 'original91fb manifest')
    fields(derived, {'schema': 'p196.retained-diagnostic-source-workspace-derived-custody.v1',
        'derived_custody_not_original_receipt': True,
        'root_approved_source_controller': CURRENT_ROUTE['exporter_controller'],
        'actual_diagnostic_controller': CURRENT_ROUTE['diagnostic_controller'],
        'original_run_conclusion': 'failure', 'original_job_conclusion': 'failure',
        'whole_original_source_run_and_job_success_required': False,
        'failed_original_parent_is_preserved_not_accepted': True,
        'whole_diagnostic_run_and_job_success_required': True,
        'diagnostic_is_not_the_source_exporter': True,
        'diagnostic_entrypoint_executed': False, 'diagnostic_api_or_download_executed': False,
        'workspace_restoration_executed': False, 'native_verification_executed': False,
        'original_primary_reacquired': False, 'original_receipts_recreated': False}, 'current derived custody')
    expected_binding = {
        'repository': 'taco-jpg/p196-algorithm', 'job': 'final_prepare', 'run_status': 'completed',
        'exporter_step_conclusion': 'success', 'authenticated_acquisition': True, 'safe_extraction': True,
        'workspace_archive_sha256': CURRENT_ROUTE['workspace_archive']['sha256'],
        'workspace_manifest_sha256': CURRENT_ROUTE['workspace_manifest']['sha256'],
        'export_receipt_sha256': CURRENT_ROUTE['export_receipt']['sha256'],
        'run_id': CURRENT_ROUTE['exporter_run'], 'run_attempt': 1,
        'controller_commit': CURRENT_ROUTE['exporter_controller'], 'job_id': CURRENT_ROUTE['exporter_job'],
        'artifact_id': CURRENT_ROUTE['original_primary']['artifact_id'],
        'artifact_bytes': CURRENT_ROUTE['original_primary']['bytes'],
        'artifact_sha256': CURRENT_ROUTE['original_primary']['sha256']}
    exact(derived['bindings'], expected_binding, 'finite original91fb provider selector bindings')
    exact(restore_request['provider_fields'],
          {name: {'pointer': ['bindings', name], 'expected': value} for name, value in expected_binding.items()},
          'unchanged4dead exact sixteen provider selectors')
    for role in ('archive', 'manifest', 'export_receipt'):
        same_descriptor(derived['selected_original_checkpoint_files'][role], files[role])
    exact(derived['original_export_receipt_complete_utf8'].encode('utf-8'), contents(export_row),
          'unchanged original exporter receipt bytes')
    archive_row = retained_large(files['archive'], CURRENT_ROUTE['workspace_archive'],
                                 'Exact original91fb 26438-member workspace archive')
    archive_custody = {
        'source_export_controller': CURRENT_ROUTE['exporter_controller'],
        'original_source_run': CURRENT_ROUTE['exporter_run'], 'original_attempt': 1,
        'original_job': CURRENT_ROUTE['exporter_job'],
        'original_run_conclusion': 'failure', 'original_job_conclusion': 'failure',
        'original_export_step_conclusion': 'success',
        'original_artifact': CURRENT_ROUTE['original_primary']['artifact_id'],
        'inner_archive': archive_row, 'member_manifest': manifest_row,
        'outer_primary_zip': CURRENT_ROUTE['original_primary'],
        'verification': 'Completed9fe78/16e237 custody and unchanged4dead restoration bind the original91fb archive. This carrier neither reacquires nor rehashes the large archives.',
        'original_index_claim': 'NEW_MATERIALIZER_INDEX_ONLY', 'native_or_component_acceptance': False}
    return {'restoration': restoration, 'restoration_row': restoration_row,
            'materialization': materialization, 'materialization_row': materialization_row,
            'restore_request': restore_request, 'restore_request_row': restore_request_row,
            'manifest': manifest, 'manifest_row': manifest_row, 'lookup': lookup,
            'exported': exported, 'export_row': export_row, 'derived': derived,
            'derived_row': derived_row, 'archive': archive_custody}


def external_provenance(request, context):
    binding, binding_row = json_input(BINDING, request['binding_receipt'], 0o600,
        'complete current16e237 failed-parent request binding receipt')
    fields(binding, {'schema': 'p196.retained-diagnostic-workspace-restoration-request-binding.v1',
        'status': 'BOUND_RESTORER_REQUEST_NOT_EXECUTED', 'executed': True,
        'derived_custody_not_original_receipt': True,
        'original_source_controller': CURRENT_ROUTE['exporter_controller'],
        'diagnostic_controller': CURRENT_ROUTE['diagnostic_controller'],
        'original_run_conclusion': 'failure', 'original_job_conclusion': 'failure',
        'workspace_restorations': 0, 'canonical_writes': 0, 'native_runs': 0,
        'remote_ref_writes': 0, 'artifact_downloads': 0, 'original_receipts_recreated': False,
        'exact_original_files_preserved': True, 'original_workspace_index_regenerated': False,
        'original_primary_reacquired': False, 'original_run_success_claimed': False,
        'diagnostic_is_not_the_source_exporter': True, 'native_acceptance': None,
        'main_publication': None, 'restoration_output': str(RESTORATION.parent),
        'restoration_receipt': str(RESTORATION)}, 'current failed-parent binder')
    exact(pin(binding['binder_source']), CURRENT_ROUTE['current_binder'], 'current binder source')
    exact(binding['binder_source']['path'], str(WORK / 'controls/bind_retained_export_restoration.py'),
          'distinct current binder alias')
    same_descriptor(binding['restorer_request'], context['restore_request_row'])
    same_descriptor(binding['derived_provider_custody'], context['derived_row'])
    same_descriptor(binding['actual_diagnostic_intake_receipt'], request['intake_receipt'])
    need(type(binding['invocation']) is list and len(binding['invocation']) == 10,
         'Actual unchanged restorer invocation is incomplete')
    exact(binding['invocation'][1:], ['-I', '-B', str(WORK / 'controls/restore_workspace.py'),
          '--request', str(BINDING.parent / 'restorer-request.json'), '--request-sha256',
          context['restore_request_row']['sha256'], '--output', str(RESTORATION.parent)],
          'actual owning restoration invocation')
    path_value(binding['invocation'][0])
    root_request, root_request_row = json_input(path_value(binding['request']['path']),
        binding['request'], 0o600, 'complete actual current16e237 request')
    exact(root_request_row['path'], str(EXTERNAL / 'caller_requests/restoration/request.json'),
          'current restoration caller request locator')
    fields(root_request, {'schema': 'p196.retained-diagnostic-workspace-restoration-binding.request.v1',
        'source_export_controller': CURRENT_ROUTE['exporter_controller'],
        'diagnostic_controller': CURRENT_ROUTE['diagnostic_controller']}, 'current binding request')
    need(set(root_request) == {'schema', 'binder_source', 'restorer_source', 'helper_sources',
         'intake_source', 'intake_request', 'intake_receipt', 'source_export_controller',
         'diagnostic_source', 'diagnostic_controller'}, 'Current binding request exact fields differ')
    same_descriptor(root_request['binder_source'], binding['binder_source'])
    exact(pin(root_request['restorer_source']), RESTORER_PIN, 'current request unchanged restorer')
    exact(pin(root_request['intake_source']), CURRENT_ROUTE['current_intake'], 'current intake source')
    exact(pin(root_request['diagnostic_source']), CURRENT_ROUTE['diagnostic_source'], 'diagnostic contract source')
    exact(root_request['helper_sources'], context['restore_request']['helper_sources'],
          'unchanged restorer helper descriptors')
    derived = context['derived']
    for key in ('actual_diagnostic_intake_receipt', 'actual_diagnostic_intake_request',
                'diagnostic_extraction_manifest', 'original_primary_member_inventory',
                'original_diagnostic_terminal'):
        same_descriptor(binding[key], derived[key])
    exact(binding['selected_original_checkpoint_files'], derived['selected_original_checkpoint_files'],
          'selected original91fb checkpoint descriptors')
    exact(binding['diagnostic_provider_files'], derived['diagnostic_provider_files'],
          'current diagnostic provider descriptors')
    exact(binding['original_provider_files'], derived['original_provider_files'],
          'retained original91fb provider descriptors')
    exact(binding['actual_checkpoint_prefix'], derived['actual_checkpoint_prefix'],
          'original91fb checkpoint prefix')
    exact(binding['original_exporter_step'], derived['actual_successful_exporter_step'],
          'original export step retained exactly')
    same_descriptor(root_request['intake_receipt'], request['intake_receipt'])
    same_descriptor(root_request['intake_request'], derived['actual_diagnostic_intake_request'])
    exact(root_request['intake_request']['path'], str(INTAKE / 'request.json'), 'current intake request path')
    intake_request, intake_request_row = json_input(INTAKE / 'request.json',
        root_request['intake_request'], 0o600, 'complete current diagnostic-wrapper intake request')
    intake, intake_row = json_input(INTAKE / 'receipt.json', request['intake_receipt'], 0o600,
        'complete current9fe78 successful diagnostic-wrapper intake receipt')
    fields(intake, {'schema': 'p196.continuation-artifact-intake.v1',
        'status': 'passed', 'executed': True, 'canonical_writes': 0, 'native_runs': 0,
        'remote_ref_writes': 0, 'original_receipts_recreated': False, 'main_publication': False},
        'current diagnostic-wrapper intake')
    fields(intake_request, {'schema': 'p196.continuation-artifact-intake-request.v1'}, 'current intake request')
    need(set(intake_request) == {'schema', 'controller', 'artifacts'}, 'Current intake exact fields differ')
    current = current_execution()
    control = {'repository': current['repository'], 'commit': current['controller_commit'],
               'ref': current['ref'], 'job': current['job'], 'execution_owner': 'agent:189'}
    exact(intake_request['controller'], control, 'actual current intake owner and controller')
    exact(intake['controller'], control, 'actual intake receipt authority')
    exact(intake['execution'], {key: current[key] for key in
                              ('run_id', 'run_attempt', 'job', 'controller_commit')},
          'actual current intake run and attempt')
    exact(intake['request'], pin(intake_request_row), 'intake request original bytes')
    exact(derived['actual_diagnostic_intake_receipt_complete_utf8'].encode('utf-8'), contents(intake_row),
          'current actual intake receipt complete bytes')
    exact(derived['actual_diagnostic_intake_request_complete_utf8'].encode('utf-8'), contents(intake_request_row),
          'current actual intake request complete bytes')
    need(type(intake['artifacts']) is list and len(intake['artifacts']) == 1
         and type(intake_request['artifacts']) is list and len(intake_request['artifacts']) == 1,
         'Only one exact diagnostic-wrapper acquisition is eligible')
    item, wanted = intake['artifacts'][0], intake_request['artifacts'][0]
    artifact = CURRENT_ROUTE['diagnostic_artifact']
    fields(wanted, {'label': 'source-export-diagnostic',
        'run_id': CURRENT_ROUTE['diagnostic_run'], 'attempt': 1,
        'job_id': CURRENT_ROUTE['diagnostic_job'],
        'controller_commit': CURRENT_ROUTE['diagnostic_controller'],
        'artifact_id': artifact['id'], 'artifact_name': artifact['name'],
        'zip': {'bytes': artifact['bytes'], 'sha256': artifact['sha256']}}, 'actual diagnostic wrapper')
    need(set(wanted) == {'label', 'run_id', 'attempt', 'job_id', 'controller_commit',
         'artifact_id', 'artifact_name', 'zip', 'max_members', 'max_uncompressed_bytes'}
         and type(wanted['max_members']) is int and 0 < wanted['max_members'] <= 100000
         and type(wanted['max_uncompressed_bytes']) is int
         and 0 < wanted['max_uncompressed_bytes'] <= 8 * 1024**3, 'Diagnostic request bounds differ')
    fields(item, {'label': 'source-export-diagnostic',
        'status': 'AUTHENTICATED_BYTES_EXTRACTED_NOT_EXECUTED',
        'authenticated_acquisition': True, 'safe_extraction': True}, 'completed diagnostic wrapper')
    exact(item['request'], wanted, 'completed diagnostic-wrapper selection')
    exact(derived['diagnostic_artifact_record'], item, 'derived actual intake record')
    exact(pin(derived['observed_intake_source']), CURRENT_ROUTE['current_intake'], 'derived intake source')
    exact(pin(derived['diagnostic_source']), CURRENT_ROUTE['diagnostic_source'], 'derived diagnostic source')
    folder = INTAKE / 'source-export-diagnostic'
    names = {'provider-run.json', 'provider-job.json', 'provider-jobs.json', 'provider-artifact.json'}
    need(set(item['provider_metadata']) == names and set(derived['diagnostic_provider_files']) == names
         and set(derived['diagnostic_provider_complete_utf8']) == names,
         'All four complete current diagnostic provider files are required')
    provider, provider_rows = {}, {}
    for name in sorted(names):
        row = observe(folder / name, pin(item['provider_metadata'][name]), mode=0o600)
        same_descriptor(derived['diagnostic_provider_files'][name], row)
        raw = contents(row)
        exact(derived['diagnostic_provider_complete_utf8'][name].encode('utf-8'), raw,
              'unchanged diagnostic provider bytes ' + name)
        provider[name], provider_rows[name] = strict(raw), row
        embed(row, 'complete authenticated diagnostic provider metadata: ' + name)
    run, job, jobs, record = (provider[name] for name in
        ('provider-run.json', 'provider-job.json', 'provider-jobs.json', 'provider-artifact.json'))
    fields(run, {'id': CURRENT_ROUTE['diagnostic_run'], 'run_attempt': 1,
        'head_sha': CURRENT_ROUTE['diagnostic_controller'], 'head_branch': CURRENT_ROUTE['diagnostic_branch'],
        'event': 'push', 'status': 'completed', 'conclusion': 'success'}, 'actual diagnostic run')
    exact(run['repository']['full_name'], 'taco-jpg/p196-algorithm', 'diagnostic repository')
    fields(job, {'id': CURRENT_ROUTE['diagnostic_job'], 'run_id': CURRENT_ROUTE['diagnostic_run'],
        'run_attempt': 1, 'name': 'inspect_original', 'head_sha': CURRENT_ROUTE['diagnostic_controller'],
        'status': 'completed', 'conclusion': 'success'}, 'actual diagnostic job')
    need(type(jobs['jobs']) is list and type(jobs['total_count']) is int
         and jobs['total_count'] == len(jobs['jobs']) <= 30, 'Diagnostic attempt job census is incomplete')
    selected = [row for row in jobs['jobs'] if row.get('id') == CURRENT_ROUTE['diagnostic_job']]
    need(len(selected) == 1, 'Diagnostic job is not unique in its actual attempt')
    for key in ('id', 'run_id', 'run_attempt', 'name', 'head_sha', 'status', 'conclusion'):
        exact(selected[0][key], job[key], 'diagnostic attempt job ' + key)
    for name in ('Preserve and inspect the original artifact', 'Retain original inspection step outcomes',
                 'Upload all original bytes and inspection custody'):
        steps = [step for step in job['steps'] if step.get('name') == name]
        need(len(steps) == 1 and type(steps[0].get('number')) is int
             and steps[0]['status'] == 'completed' and steps[0]['conclusion'] == 'success',
             'Required diagnostic step did not succeed: ' + name)
    fields(record, {'id': artifact['id'], 'name': artifact['name'], 'expired': False,
        'size_in_bytes': artifact['bytes'], 'digest': 'sha256:' + artifact['sha256']},
        'actual retained diagnostic artifact')
    fields(record['workflow_run'], {'id': CURRENT_ROUTE['diagnostic_run'],
        'head_sha': CURRENT_ROUTE['diagnostic_controller'], 'head_branch': CURRENT_ROUTE['diagnostic_branch']},
        'retained diagnostic artifact owner')
    fields(item['original_zip'], {'bytes': artifact['bytes'], 'sha256': artifact['sha256']},
           'observed complete wrapper ZIP')
    same_descriptor(derived['retained_diagnostic_wrapper_custody'],
                    {'path': str(folder / 'original-artifact.zip'), **pin(item['original_zip'])})
    wrapper = retained_large(derived['retained_diagnostic_wrapper_custody'], pin(item['original_zip']),
                             'Exact authenticated diagnostic wrapper17850852292')
    members, members_row = json_input(folder / 'extracted-members.json',
        pin(item['extraction']['manifest']), 0o600, 'complete actual wrapper extraction inventory')
    same_descriptor(derived['diagnostic_extraction_manifest'], members_row)
    fields(members, {'schema': 'p196.original-artifact-extracted-members.v1',
        'artifact_id': artifact['id'], 'original_zip': wanted['zip'], 'archived_code_executed': False},
        'actual diagnostic extraction')
    need(type(members['files']) is list, 'Actual wrapper member list required')
    rows, total = {}, 0
    for row in members['files']:
        name = relative(row['path']).as_posix()
        need(name not in rows and set(row) == {'path', 'bytes', 'sha256', 'git_blob',
             'source_zip_mode', 'materialized_mode'}
             and type(row['source_zip_mode']) is int and row['source_zip_mode'] >= 0
             and row['materialized_mode'] == '100600', 'Actual extraction row shape differs')
        rows[name] = pin(row)
        total += row['bytes']
        need(len(rows) <= wanted['max_members'] and total <= wanted['max_uncompressed_bytes'],
             'Actual extraction census exceeds its exact request bounds')
    exact(members['file_count'], len(rows), 'actual wrapper file count')
    exact(members['total_bytes'], total, 'actual wrapper bytes')
    exact(item['extraction']['file_count'], len(rows), 'completed intake file count')
    exact(item['extraction']['total_bytes'], total, 'completed intake byte count')
    suffix = 'inspection/inspection-receipt.json'
    required = (suffix, 'inspection/original-files-manifest.json', 'inspection/original-artifact.zip',
                'inspect_source_failure.py', 'inspector-source-guard.json', 'inspector-process.json',
                'job-outcomes.json', 'inspection/provider/original-attempt.json',
                'inspection/provider/original-attempt-jobs.json', 'inspection/provider/original-controller.json',
                'inspection/provider/original-artifact.json')
    prefixes = [name[:-len(suffix)] for name in rows
                if (name == suffix or name.endswith('/' + suffix))
                and all(name[:-len(suffix)] + child in rows for child in required)]
    need(len(prefixes) == 1, 'One complete authenticated diagnostic namespace required')
    prefix = prefixes[0]
    need(prefix == '' or (prefix.endswith('/') and relative(prefix[:-1]).as_posix() + '/' == prefix),
         'Noncanonical diagnostic prefix')
    exact(derived['actual_diagnostic_prefix'], prefix, 'derived diagnostic prefix')
    exact(derived['actual_checkpoint_prefix'], prefix + 'inspection/original-files/checkpoint/',
          'derived original checkpoint namespace')
    external = {'folder': folder, 'rows': rows, 'prefix': prefix,
                'binding': binding, 'binding_row': binding_row,
                'root_request_row': root_request_row, 'intake_row': intake_row,
                'intake_request_row': intake_request_row, 'provider_rows': provider_rows,
                'members_row': members_row, 'wrapper_row': wrapper}
    terminal, terminal_row = diagnostic_json(external, 'inspection/inspection-receipt.json',
        CURRENT_ROUTE['diagnostic_terminal'], 'complete original successful diagnostic terminal receipt')
    same_descriptor(derived['original_diagnostic_terminal'], terminal_row)
    exact(derived['original_diagnostic_terminal_complete_utf8'].encode('utf-8'), contents(terminal_row),
          'diagnostic terminal original bytes, without parse/reserialization')
    fields(terminal, {'schema': 'p196.original-source-restoration-failure-artifact-inspection.v1',
        'status': 'INSPECTED_ORIGINAL_FAILURE_ARTIFACT', 'exit_code': 0,
        'original_run_id': CURRENT_ROUTE['exporter_run'], 'original_attempt': 1,
        'original_job_id': CURRENT_ROUTE['exporter_job'], 'original_conclusion': 'failure',
        'artifact_id': CURRENT_ROUTE['original_primary']['artifact_id'],
        'complete_selected_original_file_frames': True, 'complete_full_member_inventory_frame': True,
        'complete_original_zip_frames': False, 'complete_original_zip_retained': True,
        'native_executed': False, 'cache_modified': False, 'main_updated': False,
        'source_mutated': False, 'proof_acceptance': 'NOT_CLAIMED'}, 'original diagnostic terminal')
    exact(terminal['inspection_execution'], {
        'GITHUB_REPOSITORY': 'taco-jpg/p196-algorithm', 'GITHUB_SHA': CURRENT_ROUTE['diagnostic_controller'],
        'GITHUB_RUN_ID': str(CURRENT_ROUTE['diagnostic_run']), 'GITHUB_RUN_ATTEMPT': '1',
        'GITHUB_REF': 'refs/heads/' + CURRENT_ROUTE['diagnostic_branch']}, 'original diagnostic execution')
    diagnostic_source = diagnostic_member(external, 'inspect_source_failure.py',
                                          CURRENT_ROUTE['diagnostic_source'])
    embed(diagnostic_source, 'complete original89d3 diagnostic source, never executed by this carrier')
    source_guard, _ = diagnostic_json(external, 'inspector-source-guard.json', role='original diagnostic source guard')
    fields(source_guard, {'expected': CURRENT_ROUTE['diagnostic_source'],
        'observed': CURRENT_ROUTE['diagnostic_source'], 'equal': True}, 'original diagnostic source guard')
    process, _ = diagnostic_json(external, 'inspector-process.json', role='original diagnostic process result')
    fields(process, {'schema': 'p196.original-source-failure-artifact-inspector-process.v1',
        'exit_code': 0, 'original_run_conclusion': 'failure', 'native_acceptance': 'NOT_CLAIMED'},
        'original diagnostic process')
    outcomes, _ = diagnostic_json(external, 'job-outcomes.json', role='original diagnostic workflow outcomes')
    fields(outcomes, {'schema': 'p196.original-source-failure-artifact-inspection-outcomes.v1',
        'inspection_control_commit': CURRENT_ROUTE['diagnostic_controller'],
        'inspection_run_id': str(CURRENT_ROUTE['diagnostic_run']), 'inspection_run_attempt': '1',
        'original_run_id': CURRENT_ROUTE['exporter_run'], 'original_run_attempt': 1,
        'original_job_id': CURRENT_ROUTE['exporter_job'], 'original_conclusion': 'failure'},
        'original diagnostic outcomes')
    fields(outcomes['steps']['inspect'], {'outcome': 'success', 'conclusion': 'success'}, 'diagnostic outcome')
    original, original_row = diagnostic_json(external, 'inspection/original-files-manifest.json',
        CURRENT_ROUTE['primary_inventory'], 'complete original91fb primary artifact member inventory')
    same_descriptor(derived['original_primary_member_inventory'], original_row)
    fields(original, {'schema': 'p196.original-restoration-failure-artifact-members.v1',
        'artifact_id': CURRENT_ROUTE['original_primary']['artifact_id'],
        'zip_bytes': CURRENT_ROUTE['original_primary']['bytes'],
        'zip_sha256': CURRENT_ROUTE['original_primary']['sha256'], 'native_acceptance': 'NOT_CLAIMED',
        'regular_file_count': 943}, 'original primary inventory')
    need(type(original['regular_files']) is list and len(original['regular_files']) == 943,
         'Exact original943 primary files required')
    primary_rows, primary_total = {}, 0
    for row in original['regular_files']:
        name = relative(row['path']).as_posix()
        need(name not in primary_rows, 'Repeated original primary member')
        primary_rows[name] = pin(row)
        nested = prefix + 'inspection/original-files/' + name
        need(nested in rows and rows[nested] == primary_rows[name],
             'A complete original primary member is missing or altered in the current wrapper')
        primary_total += row['bytes']
    nested_prefix = prefix + 'inspection/original-files/'
    exact({name[len(nested_prefix):] for name in rows if name.startswith(nested_prefix)},
          set(primary_rows), 'exhaustive retained original943 member names')
    exact(original['expanded_bytes'], primary_total, 'original primary expanded bytes')
    exact(terminal['retained_original_files'], original['regular_files'], 'original terminal inventory')
    exact(derived['original_primary_member_count'], 943, 'derived original primary count')
    external.update(primary_rows=primary_rows, primary_inventory_row=original_row,
                    terminal=terminal, terminal_row=terminal_row)
    original_zip_name = prefix + 'inspection/original-artifact.zip'
    exact(rows[original_zip_name], pin(CURRENT_ROUTE['original_primary']), 'retained primary ZIP identity')
    primary = retained_large({'path': str(folder / 'members' / original_zip_name), **rows[original_zip_name]},
                             CURRENT_ROUTE['original_primary'], 'Preserved once-acquired original91fb primary ZIP')
    same_descriptor(derived['original_primary_zip_custody'], primary)
    streamed = terminal['streamed_original_zip_custody']
    fields(streamed, {'path': 'original-artifact.zip',
        'expected_bytes': CURRENT_ROUTE['original_primary']['bytes'],
        'expected_sha256': CURRENT_ROUTE['original_primary']['sha256'],
        'network_bytes_observed': CURRENT_ROUTE['original_primary']['bytes'],
        'complete_readback_verified': True, 'published': True}, 'original primary once-only acquisition')
    exact(pin(streamed['observed']), pin(CURRENT_ROUTE['original_primary']), 'original primary observed full digest')
    for role, name in (('archive', 'source-preparation-workspace.tar.gz'),
                       ('manifest', 'workspace-members.json'), ('export_receipt', 'receipt.json')):
        wanted_name = prefix + 'inspection/original-files/checkpoint/' + name
        actual = context['restore_request']['files'][role]
        exact(actual['path'], str(folder / 'members' / wanted_name), 'current original-checkpoint file path')
        exact(pin(actual), primary_rows['checkpoint/' + name], 'checkpoint retained primary membership')
    original_provider = {}
    need(set(derived['original_provider_files']) == {'original-attempt', 'original-attempt-jobs',
         'original-controller', 'original-artifact'}, 'Four original provider records required')
    for label in sorted(derived['original_provider_files']):
        value, row = diagnostic_json(external, 'inspection/provider/' + label + '.json',
            role='complete original failed91fb provider metadata: ' + label)
        same_descriptor(derived['original_provider_files'][label], row)
        exact(derived['original_provider_complete_utf8'][label].encode('utf-8'), contents(row),
              'original provider bytes ' + label)
        original_provider[label] = value
    old_run = original_provider['original-attempt']
    fields(old_run, {'id': CURRENT_ROUTE['exporter_run'], 'run_attempt': 1,
        'head_sha': CURRENT_ROUTE['exporter_controller'], 'event': 'push',
        'status': 'completed', 'conclusion': 'failure'}, 'preserved failed original run')
    exact(old_run['repository']['full_name'], 'taco-jpg/p196-algorithm', 'original exporter repository')
    old_jobs = original_provider['original-attempt-jobs']
    need(type(old_jobs['jobs']) is list and type(old_jobs['total_count']) is int
         and old_jobs['total_count'] == len(old_jobs['jobs']) == 1, 'Original exporter attempt census differs')
    old_job = old_jobs['jobs'][0]
    fields(old_job, {'id': CURRENT_ROUTE['exporter_job'], 'run_id': CURRENT_ROUTE['exporter_run'],
        'run_attempt': 1, 'name': 'final_prepare', 'head_sha': CURRENT_ROUTE['exporter_controller'],
        'status': 'completed', 'conclusion': 'failure'}, 'preserved failed original job')
    steps = [row for row in old_job['steps'] if row.get('name') ==
             'Retain the actual workspace and every completed preparation']
    need(len(steps) == 1, 'Original exporter step is not unique')
    fields(steps[0], {'status': 'completed', 'conclusion': 'success'}, 'preserved successful original export step')
    exact(steps[0], derived['actual_successful_exporter_step'], 'original exporter step metadata')
    old_control = original_provider['original-controller']
    exact(old_control['sha'], CURRENT_ROUTE['exporter_controller'], 'original controller commit')
    exact(old_control['tree']['sha'], CURRENT_ROUTE['exporter_tree'], 'original controller tree')
    old_artifact = original_provider['original-artifact']
    fields(old_artifact, {'id': CURRENT_ROUTE['original_primary']['artifact_id'],
        'size_in_bytes': CURRENT_ROUTE['original_primary']['bytes'],
        'digest': 'sha256:' + CURRENT_ROUTE['original_primary']['sha256']}, 'original primary provider identity')
    fields(old_artifact['workflow_run'], {'id': CURRENT_ROUTE['exporter_run'],
        'head_sha': CURRENT_ROUTE['exporter_controller']}, 'original primary provider owner')
    # The restorer deliberately emits a RELATIVE descriptor. Bind its owner first,
    # then derive a separate absolute observation descriptor; never mutate its bytes.
    source_check_original = context['restoration']['source_check']
    need(set(source_check_original) == {'path', 'bytes', 'sha256', 'git_blob'},
         'Original relative source-check descriptor shape differs')
    exact(relative(source_check_original['path']).as_posix(), 'observations/source-check.json',
          'unchanged4dead relative source-check name')
    owner = path_value(binding['restoration_output'])
    exact(owner, RESTORATION.parent, 'authenticated current source-check owner')
    source_check_absolute = {'path': str(owner / relative(source_check_original['path'])),
                             **pin(source_check_original)}
    check, check_row = json_input(path_value(source_check_absolute['path']), source_check_absolute, 0o600,
        'current source check resolved from its exact authenticated restoration output')
    fields(check, {'schema': 'p196.restored-new-workspace-source-check.v1', 'executed': True,
        'head': HEAD, 'staged_tree': TREE, 'staged_entries': 19091, 'native_inputs': 7665,
        'raw_index_restored_byte_identically': True, 'old_dd7_index_claimed': False,
        'index_regenerated': False, 'original_commit_parent_lines_preserved': True,
        'network_or_history_fetch': False, 'native_compilation_or_kernel_replay': False,
        'whole_producer_workflow_acceptance_inferred': False}, 'current restored source check')
    exact(check['source_guards'], context['materialization']['final_source_guards'], 'source check guards')
    exact(pin(check['exported_index']), CANONICAL_BEFORE['index'], 'source check index')
    same_descriptor(check['original_materializer_receipt'],
                    {**context['materialization_row'], 'path': MATERIALIZATION.relative_to(R).as_posix()})
    external.update(source_check_row=check_row, source_check_original=dict(source_check_original),
                    source_check_absolute=source_check_absolute, primary_zip_row=primary)
    external['summary'] = {
        'current_binding': binding_row, 'current_binding_request': root_request_row,
        'current_intake': intake_row, 'current_intake_request': intake_request_row,
        'current_execution': current, 'current_execution_owner': 'agent:189',
        'diagnostic_provider_files': provider_rows, 'diagnostic_extraction_manifest': members_row,
        'diagnostic_wrapper': wrapper, 'original_primary_zip': primary,
        'original_primary_inventory': original_row, 'original_primary_member_count': 943,
        'actual_diagnostic_prefix': prefix, 'original_diagnostic_terminal': terminal_row,
        'diagnostic_run': CURRENT_ROUTE['diagnostic_run'], 'diagnostic_attempt': 1,
        'diagnostic_job': CURRENT_ROUTE['diagnostic_job'],
        'source_export_run': CURRENT_ROUTE['exporter_run'], 'source_export_attempt': 1,
        'source_export_job': CURRENT_ROUTE['exporter_job'],
        'source_export_run_conclusion': 'failure', 'source_export_job_conclusion': 'failure',
        'source_exporter_step_conclusion': 'success',
        'source_check_original_descriptor': dict(source_check_original),
        'source_check_authenticated_output': str(owner),
        'source_check_derived_absolute_descriptor': source_check_absolute,
        'source_check_observation': check_row,
        'original_relative_descriptor_bytes_changed': False,
        'original_primary_reacquired': False, 'large_original_bodies_rehashed_by_carrier': False,
        'component_acceptance': None, 'native_acceptance': None, 'main_publication': None}
    return external


def diagnostic_member(external, name, expected=None):
    member = external['prefix'] + relative(name).as_posix()
    need(member in external['rows'], 'Required verified diagnostic member is absent: ' + name)
    wanted = external['rows'][member]
    if expected is not None:
        exact(wanted, pin(expected), 'fixed diagnostic member identity ' + name)
    return observe(external['folder'] / 'members' / member, wanted, mode=0o600)


def diagnostic_json(external, name, expected=None, role=None):
    row = diagnostic_member(external, name, expected)
    value = strict(contents(row))
    if role is not None:
        embed(row, role)
    return value, row


def original_member(external, name, expected=None, role=None):
    name = relative(name).as_posix()
    need(name in external['primary_rows'], 'Original primary member not listed: ' + name)
    wanted = external['primary_rows'][name]
    if expected is not None:
        exact(wanted, pin(expected), 'fixed original member identity ' + name)
    row = diagnostic_member(external, 'inspection/original-files/' + name, wanted)
    if role is not None:
        embed(row, role)
    return row


def historical_prepared_context(context, external):
    retention_row = original_member(external, 'external-evidence/manifest.json',
        CURRENT_ROUTE['external_retention'], 'complete original91fb external-retention manifest')
    retention = strict(contents(retention_row))
    fields(retention, {'schema': 'p196.source-restoration.external-evidence-retention.v1',
        'status': 'COMPLETE_OBSERVED_EXTERNAL_EVIDENCE_COPIED_NOT_ACCEPTED', 'executed': True,
        'external_root_present': True, 'controller_commit': CURRENT_ROUTE['exporter_controller'],
        'run_id': str(CURRENT_ROUTE['exporter_run']), 'run_attempt': '1',
        'source_root': str(EXTERNAL), 'source_files_changed': False,
        'canonical_writes': 0, 'native_runs': 0, 'artifact_acquisitions': 0,
        'remote_ref_writes': 0, 'main_publication': None}, 'original91fb external retention')
    need(type(retention['files']) is list, 'Complete original external source/retention pairs required')
    old_rows, total = {}, 0
    for pair in retention['files']:
        source, retained = pair['source'], pair['retained']
        name = relative(source['relative_path']).as_posix()
        need(name not in old_rows and source['path'] == str(EXTERNAL / name)
             and type(source['filesystem_mode']) is int
             and 0 <= source['filesystem_mode'] <= 0o777,
             'Original external logical locator or mode differs')
        exact(pin(source), pin(retained), 'original external retained byte identity')
        exact(source['filesystem_mode'], retained['filesystem_mode'], 'original retained filesystem mode')
        path_value(retained['path'])
        need(retained['path'].endswith('/external-evidence/files/' + name),
             'Original external retained path does not preserve its logical suffix')
        primary_name = 'external-evidence/files/' + name
        need(primary_name in external['primary_rows']
             and external['primary_rows'][primary_name] == pin(source),
             'Original external retained member is not in the authenticated primary inventory')
        old_rows[name] = {'path': source['path'], **pin(source),
                          'filesystem_mode': source['filesystem_mode']}
        total += source['bytes']
    exact(retention['file_count'], len(old_rows), 'original external file count')
    exact(retention['total_bytes'], total, 'original external bytes')
    exact({'external-evidence/files/' + name for name in old_rows},
          {name for name in external['primary_rows'] if name.startswith('external-evidence/files/')},
          'complete original external-evidence member universe')
    documents, aliases = {}, {}
    for name, wanted in CURRENT_ROUTE['historical_pins'].items():
        need(name in old_rows, 'Pinned historical source is missing from original retention')
        exact(pin(old_rows[name]), pin(wanted), 'historical logical source identity')
        exact(old_rows[name]['filesystem_mode'], wanted['filesystem_mode'], 'historical logical source mode')
        physical = original_member(external, 'external-evidence/files/' + name, wanted,
            'complete historical91fb/source960 evidence; original paths and outcomes are unmodified')
        aliases[name] = {'original_descriptor': dict(old_rows[name]), 'retained_descriptor': physical,
                         'path_relocated_for_custody_only': True, 'original_body_changed': False}
        if name.endswith('.json'):
            documents[name] = strict(contents(physical))
    # These are authentic original91fb records at retained paths. Their old output
    # locators never resolve to the new E/restoration or new current execution.
    historical = documents['restoration/restoration-receipt.json']
    historical_row = aliases['restoration/restoration-receipt.json']['retained_descriptor']
    historical_logical = aliases['restoration/restoration-receipt.json']['original_descriptor']
    fields(historical, {'schema': 'p196.new-source-preparation-workspace-restoration.v1',
        'status': 'NEW_SOURCE_PREPARATION_WORKSPACE_RESTORED_NOT_ACCEPTED', 'executed': True,
        'root': str(R), 'head': HEAD, 'source_tree': TREE, 'map_git_blob': MAP_PIN['git_blob'],
        'tracked_entries': 19091, 'native_inputs': 7665, 'archive_members_restored': 26345,
        'complete_members_types_modes_bytes_verified': True,
        'new_materializer_index_restored_byte_identically': True,
        'original_receipts_preserved_byte_identically': True,
        'prepared_component_outcomes_retained_without_reexecution': True,
        'partial_or_failed_producer_phases_not_relabelled': True,
        'component_applications': 0, 'artifact_downloads': 0, 'git_fetches': 0,
        'index_regenerations': 0, 'native_verification': 'not-run', 'final_acceptance': False,
        'remote_ref_writes': 0, 'main_updated': False, 'historical_receipts_recreated': False,
        'source_only': True, 'component_application': None, 'native_acceptance': None,
        'main_publication': None}, 'historical a4ce restoration')
    exact(historical['restorer_source'], RESTORER_PIN, 'historical unchanged4dead source')
    same_descriptor(historical['retained_materializer_receipt'], context['materialization_row'])
    exact(historical['source_guards'], context['materialization']['final_source_guards'],
          'historical restored source960 guards')
    old_binding = documents['workspace_restoration_bindings/binding-receipt.json']
    fields(old_binding, {'schema': 'p196.actual-workspace-restoration-request-binding.v1',
        'status': 'BOUND_RESTORER_REQUEST_NOT_EXECUTED', 'executed': True,
        'derived_custody_not_original_receipt': True, 'successful_source_controller': SOURCE_CONTROLLER,
        'original_run_conclusion': 'success', 'original_job_conclusion': 'success',
        'workspace_restorations': 0, 'native_runs': 0, 'canonical_writes': 0,
        'artifact_downloads': 0, 'remote_ref_writes': 0, 'original_receipts_recreated': False,
        'exact_original_files_preserved': True, 'original_workspace_index_regenerated': False,
        'restoration_output': str(RESTORATION.parent), 'restoration_receipt': str(RESTORATION)},
        'original79673 binding kept only as historical source960 evidence')
    exact(pin(old_binding['binder_source']), BINDER_PIN, 'original79673 source')
    same_descriptor(old_binding['restorer_request'],
                    aliases['workspace_restoration_bindings/restorer-request.json']['original_descriptor'])
    same_descriptor(historical['request'],
                    aliases['workspace_restoration_bindings/restorer-request.json']['original_descriptor'])
    old_request = documents['workspace_restoration_bindings/restorer-request.json']
    fields(old_request, {'schema': 'p196.new-source-preparation-workspace-restoration.request.v1',
                         'repository': 'taco-jpg/p196-algorithm'}, 'historical source960 request')
    exact(pin(old_request['restorer_source']), RESTORER_PIN, 'historical restorer source')
    exact(pin(old_request['files']['archive']), ORIGINAL_INNER_ARCHIVE, 'historical source960 archive')
    same_descriptor(historical['source_archive'], old_request['files']['archive'])
    same_descriptor(historical['source_manifest'], old_request['files']['manifest'])
    old_manifest = documents['restoration/original/workspace-members.json']
    old_manifest_row = aliases['restoration/original/workspace-members.json']['retained_descriptor']
    old_export = documents['restoration/original/export-receipt.json']
    old_export_row = aliases['restoration/original/export-receipt.json']['retained_descriptor']
    old_derived = documents['restoration/original/provider-custody.json']
    exact(pin(old_request['files']['manifest']), pin(old_manifest_row), 'original source960 manifest bytes')
    exact(pin(old_request['files']['export_receipt']), pin(old_export_row), 'original source960 export bytes')
    exact(pin(old_request['files']['provider_custody']),
          pin(aliases['restoration/original/provider-custody.json']['retained_descriptor']),
          'original source960 derived custody bytes')
    fields(old_export, {'schema': 'p196.source-preparation-workspace-export.v1',
        'status': 'SOURCE_WORKSPACE_RETAINED_NOT_ACCEPTED', 'executed': True,
        'source_root': str(R), 'controller_commit': SOURCE_CONTROLLER,
        'run_id': '51768800602', 'run_attempt': '1',
        'all_archived_members_verified': True, 'native_verification': 'not-run',
        'final_acceptance': False, 'canonical_applications': 0, 'main_updated': False,
        'original_historical_receipts_recreated': False}, 'original source960 exporter')
    exact(pin(old_export['archive']), ORIGINAL_INNER_ARCHIVE, 'source960 archive receipt pin')
    same_descriptor(old_export['manifest'], {**old_manifest_row, 'path': 'workspace-members.json'})
    old_lookup = workspace_lookup(old_manifest, old_export, 26345, 'preserved original source960 manifest')
    fields(old_derived, {'schema': 'p196.actual-source-workspace-derived-custody.v1',
        'derived_custody_not_original_receipt': True, 'root_approved_source_controller': SOURCE_CONTROLLER,
        'whole_original_source_run_and_job_success_required': True,
        'workspace_restoration_executed': False, 'native_verification_executed': False,
        'original_receipts_recreated': False}, 'original source960 custody')
    for role in ('archive', 'manifest', 'export_receipt'):
        same_descriptor(old_derived['selected_original_checkpoint_files'][role], old_request['files'][role])
    exact(old_derived['original_export_receipt_complete_utf8'].encode('utf-8'), contents(old_export_row),
          'historical original exporter bytes')
    source_check_name = relative(historical['source_check']['path']).as_posix()
    exact(source_check_name, 'observations/source-check.json', 'historical relative source-check locator')
    exact(old_binding['invocation'][1:], ['-I', '-B', old_request['restorer_source']['path'],
          '--request', old_binding['restorer_request']['path'],
          '--request-sha256', old_binding['restorer_request']['sha256'],
          '--output', old_binding['restoration_output']], 'historical source-check owner invocation')
    historical_check = aliases['restoration/' + source_check_name]
    exact(pin(historical['source_check']), pin(historical_check['retained_descriptor']),
          'historical source check exact original bytes')
    exact(str(path_value(old_binding['restoration_output']) / relative(source_check_name)),
          historical_check['original_descriptor']['path'], 'historical source-check owning output')
    old_check = documents['restoration/' + source_check_name]
    fields(old_check, {'schema': 'p196.restored-new-workspace-source-check.v1', 'executed': True,
        'head': HEAD, 'staged_tree': TREE, 'staged_entries': 19091, 'native_inputs': 7665,
        'raw_index_restored_byte_identically': True, 'old_dd7_index_claimed': False,
        'index_regenerated': False, 'native_compilation_or_kernel_replay': False,
        'whole_producer_workflow_acceptance_inferred': False}, 'historical source check')
    exact(old_check['source_guards'], context['materialization']['final_source_guards'],
          'historical source check frozen input guards')
    recovery = documents['retained_source_recovery/receipt.json']
    fields(recovery, {'schema': 'p196.retained-source-recovery.v1',
        'status': 'ORIGINAL_SOURCE_WORKSPACE_INPUTS_RECOVERED_NOT_RESTORED', 'executed': True,
        'metadata_copy_count': 13, 'verified_original_member_count': 33,
        'all_current_inputs_unchanged': True, 'all_original_aliases_unchanged': True,
        'old_restoration_failure_preserved': True, 'old_execution_relabelled': False,
        'original_receipts_rewritten': False, 'original_source_downloads': 0,
        'whole_original_zip_reacquired': False, 'original_binder_invocations': 0,
        'restorer_invocations': 0, 'workspace_restored': False, 'canonical_writes': 0,
        'native_runs': 0, 'network_calls': 0, 'remote_ref_writes': 0}, 'historical c777 recovery')
    exact(pin(recovery['source']), RECOVERY_SOURCE_PIN, 'historical c777 source identity')
    exact(recovery['current_execution'], {'repository': 'taco-jpg/p196-algorithm',
        'controller_commit': CURRENT_ROUTE['exporter_controller'],
        'ref': 'refs/heads/maintenance/subject-migration-final-continuation-20261225',
        'job': 'final_prepare', 'run_id': CURRENT_ROUTE['exporter_run'], 'run_attempt': 1},
        'historical recovery execution remains original91fb')
    wrapper = documents['retained_source_wrapper_intake/receipt.json']
    fields(wrapper, {'schema': 'p196.retained-source-wrapper-intake.v1',
        'status': 'RETAINED_WRAPPER_AUTHENTICATED_EXTRACTED_NOT_SOURCE_RESTORED',
        'executed': True, 'canonical_writes': 0, 'native_runs': 0, 'remote_ref_writes': 0,
        'original_receipts_recreated': False}, 'historical c074 wrapper intake')
    exact(wrapper['controller'], {'repository': 'taco-jpg/p196-algorithm',
        'commit': CURRENT_ROUTE['exporter_controller'],
        'ref': 'refs/heads/maintenance/subject-migration-final-continuation-20261225',
        'job': 'final_prepare', 'execution_owner': 'agent:99'}, 'preserved historical agent:99')
    fields(wrapper['execution'], {'controller_commit': CURRENT_ROUTE['exporter_controller'],
        'job': 'final_prepare', 'run_id': CURRENT_ROUTE['exporter_run'], 'run_attempt': 1},
        'historical wrapper execution')
    failure = documents['review_carrier/failure.json']
    fields(failure, {'schema': 'p196.actual-restored-source-review-carrier.failure.v1',
        'status': 'FAILED_COMPLETE_INPUT_OR_TRANSPORT_NOT_ACCEPTED', 'executed': True,
        'error_type': 'RuntimeError', 'error': 'Noncanonical absolute input path',
        'input_files_held': 25, 'complete_bodies_retained_so_far': 22,
        'coordinator_or_preparer_runs': 0, 'native_runs': 0, 'git_commands': 0,
        'artifact_acquisitions': 0, 'canonical_writes': 0,
        'component_acceptance': None, 'native_acceptance': None, 'main_publication': None},
        'original d025 failure retained without relabelling')
    workspace = external['terminal']['original_workspace_receipts']
    fields(workspace, {'schema': 'p196.original91fb-selected-workspace-receipts.v1',
        'status': 'COMPLETE_ORIGINAL_RECEIPT_CUSTODY_NOT_ACCEPTANCE',
        'original_run_conclusion': 'failure', 'native_acceptance': 'NOT_CLAIMED',
        'selected_original_count': 3, 'verified_original_metadata_records': 26438,
        'archived_code_executed': False, 'unselected_file_body_hashes_recomputed': False},
        'diagnostic original91fb selected workspace receipts')
    selections = {
        MATERIALIZATION.relative_to(R).as_posix(): MATERIALIZATION_PIN,
        (OP6_CALLER / 'receipt.json').relative_to(R).as_posix(): CURRENT_ROUTE['historical_op6'],
        (OP6_COMPONENT / 'preparation-receipt.json').relative_to(R).as_posix():
            {'bytes': 6137, 'sha256': '045052c86dd4fca74cb36e4b734572e27b508b9ef558e41dcac29de51bc34485',
             'git_blob': '8fd8035f88a69dc9d86b3a5bcad44c6945089027'}}
    need(type(workspace['files']) is list and len(workspace['files']) == 3
         and {row['path'] for row in workspace['files']} == set(selections),
         'Exactly the three genuine original workspace receipts required')
    for row in workspace['files']:
        name = relative(row['path']).as_posix()
        exact(pin(row['identity']), selections[name], 'original selected workspace identity')
        member = context['lookup'][name]
        need(member['kind'] == 'file' and member['mode'] == row['original_filesystem_mode']
             and member['mtime_ns'] == row['original_mtime_ns']
             and pin(member['identity']) == selections[name],
             'Selected original receipt metadata differs from the91fb archive')
        actual = observe(R / name, row['identity'], mode=row['original_filesystem_mode'])
        exact(row['complete_utf8'].encode('utf-8'), contents(actual),
              'restored selected receipt differs from complete original diagnostic bytes')
        embed(actual, 'complete byte-exact historical workspace receipt, not a current execution')
    source960_archive = {
        'source_export_controller': SOURCE_CONTROLLER, 'original_source_run': 51768800602,
        'original_job': 160040977438, 'original_artifact': 17842043351,
        'historical_inner_archive_identity': ORIGINAL_INNER_ARCHIVE,
        'historical_member_manifest': old_manifest_row,
        'historical_outer_zip': ORIGINAL_OUTER_ZIP,
        'original_archive_body_reacquired_or_rehashed': False,
        'current_verified_body_container': context['archive'],
        'verification': 'Original source960 member/collection pins are preserved separately. Selected bodies are now read from the unchanged4dead-restored91fb workspace, whose archive is retained in the diagnostic wrapper.',
        'native_or_component_acceptance': False}
    source960_context = {'materialization': context['materialization'],
                         'materialization_row': context['materialization_row'],
                         'lookup': old_lookup, 'archive': source960_archive}
    context['historical_restoration_logical'] = historical_logical
    context['historical_restoration_retained'] = historical_row
    return {'source960_context': source960_context,
            'summary': {
                'source960_controller': SOURCE_CONTROLLER, 'source91fb_controller': CURRENT_ROUTE['exporter_controller'],
                'original91fb_run_and_job_conclusion': 'failure',
                'historical_restoration': {'original_descriptor': historical_logical,
                                            'retained_descriptor': historical_row},
                'historical_source_check': historical_check,
                'old_relative_source_check_literal': dict(historical['source_check']),
                'original_source960_manifest': old_manifest_row,
                'original_source960_archive': source960_archive,
                'original_external_retention': retention_row,
                'complete_historical_aliases': aliases,
                'historical_operational6_receipt': CURRENT_ROUTE['historical_op6'],
                'all_historical_bodies_unmodified': True,
                'old_operational6_compared_to_new_restoration': False,
                'old_preparers_or_recovery_executed': False,
                'current_execution_owner': 'agent:189',
                'component_acceptance': None, 'native_acceptance': None, 'main_publication': None}}


def original_prepared_outputs(context):
    receipt, receipt_row = json_input(PREPARATION / 'receipt.json', SOURCE_RECEIPT_PIN, 0o644,
        'complete original source960 coordinator receipt, never rerun')
    fields(receipt, {
        'schema': 'p196.source-preparation.coordinator-receipt.v1',
        'executed': True, 'status': 'PREPARED_UNAPPLIED', 'source': COORDINATOR_PIN,
        'canonical_map_index_HEAD_refs_unchanged': True, 'native_input_count': 7665,
        'canonical_writes': 0, 'applier_invocations': 0, 'builder_invocations': 0,
        'native_runs': 0, 'fixture_runs': 0, 'ref_writes': 0, 'artifact_downloads': 0,
        'materializer_invocations': 0, 'history_collector_invocations': 0,
        'actual_independent_component_acceptance': None, 'actual_native_acceptance': None,
        'original_cef7_or_NAV02_identity_claimed': False, 'P196': 'UNRESOLVED'}, 'original coordinator')
    exact(receipt['before'], receipt['after'], 'original coordinator before/after observation')
    fields(receipt['expected_source_cut'], {
        'executed': True, 'status': 'passed', 'source_tree': TREE,
        'source_spec_git_blob': SPEC, 'map_git_blob': MAP_PIN['git_blob'],
        'tracked_entries': 19091, 'native_inputs': 7665}, 'original source cut')
    same_descriptor(receipt['actual_materializer_receipt'], context['materialization_row'])
    source_row = observe(R / 'continuation_preparation_01/controls/prepare_source_components.py',
                         COORDINATOR_PIN, mode=0o644)
    embed(source_row, 'complete unchanged5500 coordinator source; not executed by this carrier')
    collection, collection_row = json_input(PREPARATION / 'prepared-output-collection.json',
        COLLECTION_PIN, 0o644, 'complete original db943 prepared-output collection')
    same_descriptor(receipt['prepared_output_collection'], collection_row)
    fields(collection, {
        'schema': 'p196.source-preparation.prepared-output-collection.v1',
        'status': 'ACTUAL_PREPARED_OUTPUTS_UNAPPLIED',
        'roots': [str(path) for path in COLLECTION_ROOTS],
        'applier_invocations': 0, 'builder_invocations': 0,
        'actual_independent_component_acceptance': None}, 'original prepared collection')
    listed = collection['files']
    need(type(listed) is list and 0 < len(listed) <= MAX_TREE_FILES
         and len(listed) == collection['file_count'], 'Original collection file census differs')
    lookup = {}
    for row in listed:
        name = row['path']
        need(name not in lookup, 'Repeated original collection path')
        path = path_value(name)
        need(any(path.is_relative_to(root) for root in COLLECTION_ROOTS)
             or path == DOC_WORK / 'RECOVERY.md', 'Unexpected original collection path')
        lookup[name] = row
        member = context['lookup'].get(path.relative_to(R).as_posix())
        need(member is not None and member['kind'] == 'file'
             and member['mode'] == row['filesystem_mode']
             and pin(member['identity']) == pin(row), 'Original archive member does not bind collected output')
    need(sum(row['bytes'] for row in listed) == collection['total_bytes'] <= MAX_COLLECTION_BYTES,
         'Original collection byte census differs')
    observed = []
    for root in COLLECTION_ROOTS:
        observed.extend(bounded_tree(root))
    observed.append(observe(DOC_WORK / 'RECOVERY.md'))
    need(len(observed) == len(lookup)
         and {row['path']: row for row in observed} == lookup,
         'Actual prepared output bodies/modes or full membership differ from original collection')
    for key in ('capture_seal', 'constant_builder_port', 'three_document_preparation', 'report170_preparation'):
        referenced = receipt[key]
        need(referenced['path'] in lookup, 'Original completed component receipt is outside collection')
        same_descriptor(referenced, lookup[referenced['path']])
    review, review_row = json_input(PREPARATION / 'bounded-review-files.json',
        receipt['bounded_review_files'], 0o644, 'complete original bounded-review-files selection')
    fields(review, {'schema': 'p196.source-preparation.bounded-review-file-list.v1',
        'status': 'ACTUAL_PREPARED_INPUTS_AWAITING_INDEPENDENT_REVIEW',
        'actual_independent_component_acceptance': None}, 'original review selection')
    for key, source_key in [('capture_seal', 'capture_seal'), ('constant_port', 'constant_builder_port'),
                            ('three_document_receipt', 'three_document_preparation'),
                            ('report170_receipt', 'report170_preparation')]:
        exact(review[key], receipt[source_key], 'review receipt ' + key)
    report_selected = {
        'preparation-receipt.json', 'control_v2/apply.py',
        'packet/application.json', 'packet/preservation-operations.json',
        'packet/input-identities.json', 'review/map-splices.json',
        'review/prepared-source-pin-spans.json'}
    required = set()
    large = set()
    for name in lookup:
        path = Path(name)
        if (path.is_relative_to(CAPTURE) or path.is_relative_to(BUILDER_PORT)
                or path.is_relative_to(DOC_WORK / 'packet') or path.is_relative_to(DOC_WORK / 'control')):
            required.add(name)
        elif path.is_relative_to(REPORT_COMPONENT):
            relative_name = path.relative_to(REPORT_COMPONENT).as_posix()
            if relative_name in {'review/map.before', 'review/map.after-unapplied', 'review/index.before'}:
                large.add(name)
            if relative_name in report_selected or relative_name.startswith('packet/provenance/'):
                required.add(name)
    rows = review['files']
    need(type(rows) is list and len(rows) == review['file_count']
         and len({row['path'] for row in rows}) == len(rows)
         and {row['path'] for row in rows} == required,
         'Original complete bounded-review selection differs from unchanged5500 rules')
    for row in rows:
        exact({key: row[key] for key in lookup[row['path']]}, lookup[row['path']], 'review selected descriptor')
        exact(row['complete_body_embedded'], False, 'original list is not a body carrier')
        embed(lookup[row['path']], row['review_role'])
    large_rows = review['full_map_and_raw_index_custody']
    need(type(large_rows) is list and len(large_rows) == len(large)
         and {row['path'] for row in large_rows} == large, 'Original map/index custody universe differs')
    for row in large_rows:
        exact({key: row[key] for key in lookup[row['path']]}, lookup[row['path']], 'large original descriptor')
        add_custody(lookup[row['path']],
            'Complete bytes verified against db943 and original source960 member manifest; full body retained in the exact original workspace archive, not embedded in this bounded carrier.',
            context['archive'])
    omitted = []
    for name in sorted(set(lookup) - required - large):
        omitted.append({'descriptor': lookup[name], 'qualification':
            'Complete bytes and mode were verified against the original collection and source960 archive. Not selected by the original bounded-review list; earlier DATA remains separately reviewed.'})
    return {'receipt': receipt_row, 'collection': collection_row, 'bounded_review_files': review_row,
            'all_collected_files_verified': len(listed),
            'all_collected_bytes_verified': collection['total_bytes'],
            'selected_complete_body_paths': sorted(required),
            'not_selected_by_original_review_list': omitted,
            'native_or_component_acceptance_inferred': False}



def operational_prepared_outputs(request, context):
    caller, caller_row = json_input(OP6_CALLER / 'receipt.json', request['operational6_receipt'],
        role='preserved original91fb operational6 installer/preparer caller receipt; not a new execution')
    exact(pin(caller_row), CURRENT_ROUTE['historical_op6'], 'exact preserved98074 caller receipt')
    fields(caller, {
        'schema': 'p196.operational-custody-six.restored-caller.v1',
        'status': 'PREPARED_UNAPPLIED_PENDING_ACTUAL_COMPONENT_REVIEW', 'executed': True,
        'caller': OP6_CALLER_PIN, 'source_tree': TREE, 'tracked_entries': 19091,
        'native_inputs': 7665, 'installed_count': 14,
        'complete_source_file_rows_equal_after': True, 'raw_index_and_refs_unchanged': True,
        'installed_bytes_and_modes_unchanged': True, 'canonical_writes': 0,
        'canonical_object_imports': 0, 'staging_calls': 0, 'transaction_calls': 0,
        'native_runs': 0, 'tests_run': 0, 'artifact_acquisitions': 0, 'remote_ref_writes': 0,
        'actual_independent_component_review': None, 'canonical_application': None,
        'P196': 'UNRESOLVED'}, 'operational6 caller')
    exact(caller['controller_commit'], CURRENT_ROUTE['exporter_controller'], 'historical operational6 controller')
    same_descriptor(caller['restoration_receipt'], context['historical_restoration_logical'])
    same_descriptor(caller['preserved_original_materialization_receipt'], context['materialization_row'])
    exact(caller['source_guards_before'], context['materialization']['final_source_guards'], 'op6 before guards')
    exact(caller['source_guards_after'], caller['source_guards_before'], 'op6 after guards')
    all_rows = bounded_tree(OP6)
    all_lookup = {row['path']: row for row in all_rows}
    expected_op6 = {str(R / name): row for name, row in context['lookup'].items()
                    if name.startswith(OP6.relative_to(R).as_posix() + '/') and row['kind'] == 'file'}
    exact(set(all_lookup), set(expected_op6), 'complete preserved original91fb operational6 file universe')
    for name, row in all_lookup.items():
        member = expected_op6[name]
        exact(pin(row), pin(member['identity']), 'preserved operational6 original archive body')
        exact(row['filesystem_mode'], member['mode'], 'preserved operational6 original archive mode')
    installed = caller['installed_records']
    need(type(installed) is list and len(installed) == 14
         and len({row['path'] for row in installed}) == 14, 'Exactly fourteen installed original controls/data required')
    for row in installed:
        path = path_value(row['path'])
        need(path.is_relative_to(OP6) and path != OP6
             and row['path'] in all_lookup, 'Operational installed source escaped its fixed namespace')
        current = all_lookup[row['path']]
        exact(pin(current), pin(row), 'operational installed source digest')
        exact(current['filesystem_mode'], row['mode'], 'operational installed source mode')
    preparation, preparation_row = json_input(OP6_COMPONENT / 'preparation-receipt.json',
        caller['actual_preparation_receipt'], role='actual six-row append preparation receipt; unapplied')
    fields(preparation, {
        'schema': 'p196.operational-custody-six.actual-preparation.v1',
        'executed': True, 'status': 'PREPARED_UNAPPLIED',
        'component': str(OP6_COMPONENT), 'target': str(TARGET),
        'base_commit': '517b895d18591aaa1fb7730d1e016de89cc23153',
        'source_tree_at_preparation': TREE, 'payloads': 6, 'payload_bytes': 2781421,
        'new_files_appends': 6, 'existing_replacements': 0, 'native_inputs': 7665,
        'native_input_identity_sha256': NATIVE_IDENTITY,
        'source_pin_substitutions': 3, 'source_pin_inverse_equal': True,
        'complete_map_preimages_retained': True, 'complete_index_preimage_retained': True,
        'opaque_original_bodies_rewritten': False, 'raw_zip_acquisitions': 0,
        'historical_outcomes_relabelled': False, 'canonical_writes': 0,
        'canonical_object_imports': 0, 'staging_calls': 0, 'transaction_calls': 0,
        'native_runs': 0, 'tests_run': 0, 'remote_refs_changed': 0,
        'actual_independent_component_review': None, 'canonical_application': None,
        'source_preparer': OP6_PREPARER_PIN}, 'operational6 preparation')
    exact(preparation['source_guards'], caller['source_guards_before'], 'prepared source guards')
    same_descriptor(preparation['actual_source_materialization_receipt'], context['materialization_row'])
    applier_row = observe(OP6_COMPONENT / 'control_v2/apply.py', preparation['applier'], mode=0o644)
    embed(applier_row, 'complete actual prepared operational6 applier; never invoked by this carrier')
    same_descriptor(caller['actual_prepared_applier'], applier_row)
    input_ids, input_ids_row = json_input(OP6_COMPONENT / 'packet/input-identities.json',
        preparation['input_identities'], 0o644, 'complete actual operational6 input identity manifest')
    same_descriptor(caller['actual_prepared_input_manifest'], input_ids_row)
    fields(input_ids, {'schema': 'p196.operational-custody-six.input-identities.v1',
                     'base_commit': '517b895d18591aaa1fb7730d1e016de89cc23153'}, 'operational6 pins')
    rows = input_ids['files']
    need(type(rows) is list and len(rows) == 18
         and len({row['path'] for row in rows}) == 18, 'Complete eighteen-file original component pin set required')
    packet_lookup = {}
    for row in rows:
        name = relative(row['path']).as_posix()
        path = OP6_COMPONENT / 'packet' / name
        exact(row['mode'], '100644', 'component Git mode')
        need(str(path) in all_lookup, 'Pinned operational component input absent')
        current = all_lookup[str(path)]
        exact(pin(row), pin(current), 'operational packet identity')
        exact(current['filesystem_mode'], 0o644, 'operational packet filesystem mode')
        packet_lookup[name] = current
    packet_paths = {name for name in all_lookup if Path(name).is_relative_to(OP6_COMPONENT / 'packet')}
    need(packet_paths == {row['path'] for row in packet_lookup.values()} | {str(OP6_COMPONENT / 'packet/input-identities.json')},
         'Actual operational packet contains an unaccounted or missing file')
    application, _ = json_input(OP6_COMPONENT / 'packet/application.json',
        packet_lookup['application.json'], role='complete actual operational6 application manifest')
    operations, _ = json_input(OP6_COMPONENT / 'packet/preservation-operations.json',
        packet_lookup['preservation-operations.json'], role='complete actual six append preservation operations')
    fields(application, {'schema': 'p196.operational-custody-six.application.v1',
        'base_commit': '517b895d18591aaa1fb7730d1e016de89cc23153',
        'target': str(TARGET), 'expected_head': HEAD,
        'actual_independent_component_review': None, 'canonical_application': None}, 'op6 application')
    need(type(application['files']) is list and len(application['files']) == 6
         and type(operations['operations']) is list and len(operations['operations']) == 6,
         'Exactly six actual append operations required')
    fields(operations, {'base_commit': '517b895d18591aaa1fb7730d1e016de89cc23153',
                        'map_path': MAP}, 'op6 preservation operations')
    scope = {row['path']: row for row in preparation['source_scope']}
    need(len(scope) == 6, 'Prepared original six-body scope differs')
    payload_names = set()
    selected_destinations = set()
    for item, operation in zip(application['files'], operations['operations']):
        name = relative(item['path']).as_posix()
        need(name.startswith('docs/audit/history/operational-custody/')
             and name not in selected_destinations and name in scope, 'Unexpected operational custody destination')
        selected_destinations.add(name)
        fields(item, {'operation': 'add', 'accounting_collection': 'new_files',
                      'baseline_absent': True, 'before': None}, 'six-body addition')
        fields(operation, {'operation': 'append', 'collection': 'new_files',
                           'selector': {'path': name}, 'before': None}, 'six-body append')
        payload = relative(item['payload']).as_posix()
        row_path = relative(item['preservation_after']).as_posix()
        need(payload in packet_lookup and row_path in packet_lookup
             and operation['after_file'] == row_path, 'Actual append payload/row binding differs')
        exact(pin(packet_lookup[payload]), pin(item['after']), 'six-body final payload identity')
        exact(pin(scope[name]), pin(item['after']), 'six original DATA payload identities')
        payload_names.add(str(OP6_COMPONENT / 'packet' / payload))
        row_value, row_descriptor = json_input(OP6_COMPONENT / 'packet' / row_path,
            packet_lookup[row_path], role='complete actual appended preservation row')
        canonical = json.dumps(row_value, sort_keys=True, separators=(',', ':'), ensure_ascii=False).encode('utf-8')
        need(hashlib.sha256(canonical).hexdigest() == operation['after_canonical_sha256'],
             'Actual append row canonical hash differs')
    native, native_row = json_input(OP6_COMPONENT / 'packet/native/native-input-inventory.json',
        NATIVE_PIN, 0o644, 'unchanged original native inventory; complete body alias allowed')
    need(type(native['repository_inputs']) is list and len(native['repository_inputs']) == 7665
         and native['native_input_identity_sha256'] == NATIVE_IDENTITY,
         'Operational native inventory does not retain the fixed universe')
    splices, splices_row = json_input(OP6_COMPONENT / 'review/map-splices.json',
        role='complete actual bounded map splices and retained original inverse statement')
    fields(splices, {'full_byte_inverse_verified': True, 'applied': False}, 'op6 splice receipt')
    before_map = all_lookup[str(OP6_COMPONENT / 'review/map.before')]
    after_map = all_lookup[str(OP6_COMPONENT / 'review/map.after-unapplied')]
    before_index = all_lookup[str(OP6_COMPONENT / 'review/index.before')]
    exact(pin(before_map), MAP_PIN, 'actual complete op6 map preimage')
    exact(pin(before_index), CANONICAL_BEFORE['index'], 'actual complete op6 index preimage')
    exact(pin(splices['before']), pin(before_map), 'map-splice before body')
    exact(pin(splices['after']), pin(after_map), 'map-splice after body')
    excluded = {str(OP6_COMPONENT / 'review/map.before'),
                str(OP6_COMPONENT / 'review/map.after-unapplied'),
                str(OP6_COMPONENT / 'review/index.before'), str(OP6_CALLER / 'before/index')}
    source_payload_ids = {tuple(pin(scope[name]).values()) for name in scope}
    for row in all_rows:
        if row['path'] in excluded or row['path'] in payload_names or tuple(pin(row).values()) in source_payload_ids:
            add_custody(row,
                'Actual bytes and mode were verified in the prepared operational workspace. This body is not embedded; the complete file must remain in the subsequent whole-workspace export/artifact. No future archive/run/upload identity is claimed here.')
        else:
            embed(row, 'complete actual operational6 control, request, original provenance, source pins, phase or review evidence')
    phase = caller['phase']
    for key in ('launcher', 'phase', 'log'):
        row = observe(path_value(phase[key]['path']), phase[key])
        embed(row, 'actual operational6 execution evidence: ' + key)
    phase_value, _ = json_input(path_value(phase['phase']['path']), phase['phase'])
    fields(phase_value, {'schema_version': 1, 'phase': 'prepare-operational-custody-six',
        'status': 'passed', 'returncode': 0, 'runner_exit_code': 0,
        'argv_exact': True, 'interruption_signal': None}, 'actual operational6 phase')
    return {'execution_scope': 'PRESERVED_ORIGINAL91FB_NOT_RERUN',
            'historical_controller': CURRENT_ROUTE['exporter_controller'],
            'historical_restoration': context['historical_restoration_retained'],
            'caller_receipt': caller_row, 'actual_preparation_receipt': preparation_row,
            'actual_applier': applier_row, 'actual_input_identities': input_ids_row,
            'actual_map_splices': splices_row, 'all_component_and_caller_files_verified': len(all_rows),
            'unchanged_known_DATA_payloads_not_embedded': sorted(payload_names),
            'large_file_custody_status': 'CURRENT_WORKSPACE_BYTES_VERIFIED_SUBSEQUENT_EXPORT_REQUIRED',
            'actual_component_acceptance': None, 'canonical_application': None}



def frame_transport(raw, compressed, source_pin):
    need(gzip.decompress(compressed) == raw, 'Compressed review carrier round trip differs')
    data = base64.b64encode(compressed).decode('ascii')
    chunks = [data[offset:offset + FRAME_CHARS] for offset in range(0, len(data), FRAME_CHARS)]
    need(chunks and len(chunks) <= 512, 'Framed carrier exceeds bounded part count')
    begin = {'kind': 'BEGIN', 'schema': 'p196.review-carrier-stdout.v1', 'parts': len(chunks),
             'encoding': 'gzip+base64', 'uncompressed': identity(raw), 'compressed': identity(compressed),
             'carrier_source': source_pin,
             'status': 'COMPLETE_REVIEW_INPUT_NOT_COMPONENT_NATIVE_OR_MAIN_ACCEPTANCE'}
    lines = [FRAME_PREFIX + ' ' + encoded(begin).decode('utf-8').rstrip('\n')]
    for number, chunk in enumerate(chunks, 1):
        value = {'kind': 'PART', 'sequence': number, 'parts': len(chunks),
                 'base64_sha256': hashlib.sha256(chunk.encode('ascii')).hexdigest(), 'base64': chunk}
        lines.append(FRAME_PREFIX + ' ' + encoded(value).decode('utf-8').rstrip('\n'))
    end = {'kind': 'END', 'parts': len(chunks), 'uncompressed': identity(raw), 'compressed': identity(compressed),
           'complete': True, 'component_acceptance': None, 'native_acceptance': None, 'main_publication': None}
    lines.append(FRAME_PREFIX + ' ' + encoded(end).decode('utf-8').rstrip('\n'))
    framed = ('\n'.join(lines) + '\n').encode('utf-8')
    need(len(framed) <= MAX_STDOUT_BYTES, 'Complete framed stdout exceeds6MiB; retain full local carrier and fail without truncation')
    return framed, {'parts': len(chunks), 'stdout_bytes': len(framed),
                    'stdout_sha256': hashlib.sha256(framed).hexdigest(),
                    'prefix': FRAME_PREFIX, 'encoding': 'gzip+base64',
                    'uncompressed': identity(raw), 'compressed': identity(compressed)}

def build(args):
    global OWNED_OUTPUT, STARTED, CANONICAL_BEFORE
    STARTED = time.monotonic()
    need(sys.platform == 'linux' and sys.flags.isolated == 1 and sys.flags.optimize == 0
         and sys.dont_write_bytecode, 'Explicit nonoptimized python3 -I -B invocation required')
    for name, expected in [('GIT_OPTIONAL_LOCKS', '0'), ('GIT_NO_LAZY_FETCH', '1'), ('PYTHONOPTIMIZE', '0')]:
        exact(os.environ.get(name), expected, 'read-only environment ' + name)
    exact(os.environ.get('GITHUB_REPOSITORY'), 'taco-jpg/p196-algorithm', 'actual repository')
    exact(os.environ.get('GITHUB_REF'), 'refs/heads/maintenance/subject-migration-final-continuation-20261225',
          'actual preparation ref')
    exact(os.environ.get('GITHUB_JOB'), 'final_prepare', 'actual preparation job')
    exact(os.environ.get('GITHUB_EVENT_NAME'), 'push', 'actual preparation event')
    need(HEX40.fullmatch(os.environ.get('GITHUB_SHA', '')), 'Actual controller commit required')
    exact(str(args.output), str(OUT), 'fixed output path')
    need(EXTERNAL.resolve(strict=True) == EXTERNAL and EXTERNAL.is_dir()
         and R.resolve(strict=True) == R and R.is_dir() and TARGET.resolve(strict=True) == TARGET,
         'Actual external and restored roots must be real')
    need(not OUT.exists() and not OUT.is_symlink() and OUT.parent.resolve(strict=True) == EXTERNAL,
         'Fresh external review output is required')
    need(args.request.is_absolute() and args.request.is_relative_to(EXTERNAL)
         and not args.request.is_relative_to(OUT) and HEX64.fullmatch(args.request_sha256),
         'Bound request must be outside canonical/restoration output')
    request_row = observe(args.request, maximum=262144)
    exact(request_row['sha256'], args.request_sha256, 'actual request SHA256')
    request_raw = contents(request_row)
    request = strict(request_raw)
    exact(str(args.request), str(REVIEW_CALLER / 'request.json'), 'distinct current review request path')
    expected_keys = {'schema', 'self_source', 'restoration_receipt', 'binding_receipt',
                     'intake_receipt', 'operational6_receipt', 'bootstrap_receipt'}
    need(type(request) is dict and set(request) == expected_keys
         and request['schema'] == 'p196.restored-source-review-carrier.request.v1',
         'Exact fixed carrier request shape required')
    locations = {'self_source': SELF, 'restoration_receipt': RESTORATION,
                 'binding_receipt': BINDING, 'intake_receipt': INTAKE / 'receipt.json',
                 'operational6_receipt': OP6_CALLER / 'receipt.json',
                 'bootstrap_receipt': BOOTSTRAP}
    for name, path in locations.items():
        row = request[name]
        need(type(row) is dict
             and set(row) == {'path', 'bytes', 'sha256', 'git_blob', 'filesystem_mode'},
             'All actual identity/mode fields must be bound: ' + name)
        pin(row)
        exact(row['path'], str(path), 'fixed request path ' + name)
        need(type(row['filesystem_mode']) is int and 0 <= row['filesystem_mode'] <= 0o777,
             'Actual descriptor mode remains unbound')
    exact(request['self_source']['filesystem_mode'], 0o644, 'installed carrier source mode')
    exact(str(Path(__file__).absolute()), str(SELF), 'actual installed carrier path')
    self_row = observe(SELF, request['self_source'], mode=0o644)
    self_raw = contents(self_row)
    os.umask(0o077)
    OUT.mkdir(mode=0o700)
    OWNED_OUTPUT = (OUT.lstat().st_dev, OUT.lstat().st_ino)
    put('request.original.json', request_raw)
    put('executed-source.py', self_raw)
    embed(self_row, 'complete exact carrier source, executed only as a read-only transport')
    embed(request_row, 'complete actual root-bound carrier request')
    CANONICAL_BEFORE = canonical_snapshot()
    bootstrap = bootstrap_context(request, request_row)
    context = restored_context(request)
    external = external_provenance(request, context)
    historical = historical_prepared_context(context, external)
    original = original_prepared_outputs(historical['source960_context'])
    operational = operational_prepared_outputs(request, context)
    guard_inputs()
    for name, previous in REFERENCED_LARGE.items():
        path = path_value(name)
        allowed(path)
        need(stamp(path.lstat()) == previous, 'Retained original archive custody changed')
    after = canonical_snapshot()
    exact(after, CANONICAL_BEFORE, 'read-only carrier before/after canonical guards')
    guard_inputs()
    observations = {
        'schema': 'p196.review-carrier.input-observations.v1',
        'files': [{'descriptor': row, 'stat': list(state)} for row, state in WATCHED.values()],
        'tree_memberships': TREES, 'referenced_archives_not_rehashed': [
            {'path': name, 'stat': list(value)} for name, value in REFERENCED_LARGE.items()],
        'canonical_before': CANONICAL_BEFORE, 'canonical_after': after,
        'all_held_inputs_unchanged': True}
    observation_row = put('input-observations.json', encoded(observations))
    carrier = {
        'schema': 'p196.actual-restored-source-review-carrier.v1',
        'status': 'COMPLETE_REVIEW_INPUT_UNAPPLIED_NOT_ACCEPTED', 'executed': True,
        'created_at_utc': dt.datetime.now(dt.timezone.utc).isoformat(),
        'source': pin(self_row), 'actual_request': request_row,
        'actual_source_cut': {'head': HEAD, 'staged_tree': TREE, 'map': MAP_PIN,
                              'tracked_entries': 19091, 'native_inputs': 7665},
        'original_source960_stdout_observation': SOURCE_OBSERVATION,
        'original_prepared_output_validation': original,
        'actual_new_host_restoration': context['restoration_row'],
        'actual_current_bootstrap': bootstrap,
        'actual_external_provenance': external['summary'],
        'preserved_original91fb_preparation_lineage': historical['summary'],
        'preserved_original91fb_operational6_preparation': operational,
        'complete_records': [RECORDS[name] for name in sorted(RECORDS)],
        'complete_unique_bodies': BODIES,
        'complete_record_count': len(RECORDS), 'unique_body_count': len(BODIES),
        'unique_body_bytes': TOTAL_BODY_BYTES,
        'body_alias_rule': 'Each complete record resolves to one exact bytes/SHA256/Git-blob body in this carrier. Filesystem mode remains in each logical descriptor; aliases never discard a body or provenance.',
        'qualified_full_archive_custody': CUSTODY,
        'original_source_workspace_archive': context['archive'],
        'new_operational_workspace_export': {
            'status': 'NOT_OBSERVED_BY_THIS_CARRIER',
            'requirement': 'Retain every unembedded operational file and this complete carrier in the subsequent full workspace export and actual provider artifact. No future archive/run/artifact identity is supplied here.'},
        'actual_input_observations': observation_row,
        'canonical_guards_unchanged': True, 'raw_index_regenerated': False,
        'native_input_universe_changed': False, 'original_receipts_recreated': False,
        'original_failure_statuses_relabelled': False,
        'canonical_writes': 0, 'coordinator_or_preparer_runs': 0, 'transaction_calls': 0,
        'native_runs': 0, 'test_runs': 0, 'git_commands': 0, 'artifact_acquisitions': 0,
        'remote_ref_writes': 0, 'component_acceptance': None, 'native_acceptance': None,
        'main_publication': None, 'P196': 'UNRESOLVED'}
    raw = encoded(carrier)
    need(len(raw) <= MAX_CARRIER_BYTES, 'Complete uncompressed carrier exceeds hard bound')
    body_row = put('complete-review-carrier.json', raw)
    compressed = gzip.compress(raw, compresslevel=9, mtime=0)
    compressed_row = put('complete-review-carrier.json.gz', compressed)
    frames, transport = frame_transport(raw, compressed, pin(self_row))
    frames_row = put('stdout-frames.txt', frames)
    guard_inputs()
    exact(canonical_snapshot(), CANONICAL_BEFORE, 'canonical guards immediately before emission')
    put('receipt.prepared.json', encoded({
        'schema': 'p196.actual-restored-source-review-carrier.receipt.v1',
        'status': 'COMPLETE_CARRIER_PREPARED_STDOUT_EMISSION_PENDING', 'executed': True,
        'carrier': body_row, 'compressed': compressed_row, 'frames': frames_row,
        'transport': transport, 'canonical_guards_unchanged': True,
        'complete_records': len(RECORDS), 'unique_body_count': len(BODIES),
        'component_acceptance': None, 'native_acceptance': None, 'main_publication': None}))
    view = memoryview(frames)
    while view:
        count = os.write(1, view[:65536])
        need(count > 0, 'Original stdout made no progress')
        view = view[count:]
    guard_inputs()
    exact(canonical_snapshot(), CANONICAL_BEFORE, 'canonical guards after emission')
    put('receipt.json', encoded({
        'schema': 'p196.actual-restored-source-review-carrier.receipt.v1',
        'status': 'COMPLETE_REVIEW_CARRIER_EMITTED_NOT_ACCEPTED', 'executed': True,
        'source': pin(self_row), 'request': request_row,
        'carrier': body_row, 'compressed': compressed_row, 'frames': frames_row,
        'transport': transport, 'stdout_complete': True,
        'complete_records': len(RECORDS), 'unique_body_count': len(BODIES),
        'all_original_collection_files_verified': original['all_collected_files_verified'],
        'all_operational_files_verified': operational['all_component_and_caller_files_verified'],
        'canonical_guards_unchanged': True, 'all_held_inputs_unchanged': True,
        'elapsed_seconds': round(time.monotonic() - STARTED, 6),
        'canonical_writes': 0, 'coordinator_or_preparer_runs': 0, 'transaction_calls': 0,
        'native_runs': 0, 'test_runs': 0, 'artifact_acquisitions': 0, 'git_commands': 0,
        'remote_ref_writes': 0, 'component_acceptance': None, 'native_acceptance': None,
        'main_publication': None, 'P196': 'UNRESOLVED'}))
    return 0

def interrupted(_signum, _frame):
    raise RuntimeError('Bounded review-carrier deadline or interruption')

def hard_stop(_signum, _frame):
    os.write(2, b'P196_REVIEW_CARRIER_CLEANUP_DEADLINE\n')
    os._exit(124)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--request', type=Path, required=True)
    parser.add_argument('--request-sha256', required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    signal.signal(signal.SIGALRM, interrupted)
    signal.signal(signal.SIGTERM, interrupted)
    signal.signal(signal.SIGINT, interrupted)
    signal.setitimer(signal.ITIMER_REAL, WORK_SECONDS)
    try:
        result = build(args)
        signal.setitimer(signal.ITIMER_REAL, 0)
        return result
    except BaseException as error:
        signal.setitimer(signal.ITIMER_REAL, 0)
        signal.signal(signal.SIGALRM, hard_stop)
        signal.signal(signal.SIGTERM, hard_stop)
        signal.signal(signal.SIGINT, hard_stop)
        signal.setitimer(signal.ITIMER_REAL, CLEANUP_SECONDS)
        failure = {'schema': 'p196.actual-restored-source-review-carrier.failure.v1',
                   'status': 'FAILED_COMPLETE_INPUT_OR_TRANSPORT_NOT_ACCEPTED', 'executed': True,
                   'error_type': type(error).__name__, 'error': str(error),
                   'traceback': traceback.format_exc(), 'input_files_held': len(WATCHED),
                   'complete_bodies_retained_so_far': len(BODIES),
                   'partial_outputs_preserved': OWNED_OUTPUT is not None,
                   'canonical_writes': 0, 'coordinator_or_preparer_runs': 0,
                   'native_runs': 0, 'artifact_acquisitions': 0, 'git_commands': 0,
                   'component_acceptance': None, 'native_acceptance': None, 'main_publication': None}
        if OWNED_OUTPUT is not None:
            try:
                put('failure.json', encoded(failure))
            except BaseException as retention_error:
                failure['failure_receipt_error'] = {
                    'type': type(retention_error).__name__, 'message': str(retention_error)[:1024]}
        message = {'status': failure['status'], 'error_type': failure['error_type'],
                   'error': str(error)[:2048], 'output': str(OUT),
                   'failure_receipt_error': failure.get('failure_receipt_error')}
        os.write(2, encoded(message))
        signal.setitimer(signal.ITIMER_REAL, 0)
        return 1

if __name__ == '__main__':
    raise SystemExit(main())
