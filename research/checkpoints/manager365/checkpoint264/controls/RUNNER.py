#!/usr/bin/env python3
"""Fixed eight-module continuation; original strict/replay/full-audit engine."""
import base64, gzip, hashlib, io, json, os, re, resource, signal
import subprocess, sys, tarfile, time, traceback, urllib.request, zlib
from pathlib import Path, PurePosixPath
MODULE = "P196.Direct196Nongrowth.KFourUnitFourZeroThirdSourceImpossibleActual"
REPO = "taco-jpg/p196-algorithm"
TASK = "p196-root949-zero-third-ancestry-eight-module-continuation"
BRANCH = "ci/root949-three-four-ten-native"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
CHECKER_REF = "e11f65c651edd58d68ba260015d2bfde5102cd7f"
FIXED_TARGETS = json.loads(r'''[
  {
    "module": "P196.Direct196Nongrowth.KFourUnitFourZeroThirdEarlierStepCore",
    "source_git_blob": "5b9b2a7992659e92824d63cb12d21356e5bf1d32",
    "audit_git_blob": "e80a0ba9a07bc12876b8e2d1686dbb97154c920c",
    "imports": [
      "P196.Direct196Nongrowth.KFourUnitFourZeroThirdSourceNineCore"
    ],
    "audit_module": "ImportedAudits.Root949AncestryElevenM04",
    "audit_examples": 1,
    "audit_arguments": 20,
    "source_queries": [
      "Direct196Nongrowth.KFourUnitFourZeroThirdEarlierStepCore.three_step_fixed_nine_source_restriction"
    ],
    "audit_queries": [
      "Direct196Nongrowth.KFourUnitFourZeroThirdEarlierStepCore.three_step_fixed_nine_source_restriction"
    ]
  },
  {
    "module": "P196.Direct196Nongrowth.KFourUnitFourZeroThirdEarlierStepActual",
    "source_git_blob": "1d2b846b92445131a0033d6ed0c7ead79cdab498",
    "audit_git_blob": "6ca55edeb3f6159998ca2b5bdb932b50fae35fd0",
    "imports": [
      "P196.Direct196Nongrowth.KFourUnitFourZeroThirdEarlierStepCore",
      "P196.Direct196Nongrowth.KFourUnitFourZeroThirdSourceNineActual"
    ],
    "audit_module": "ImportedAudits.Root949AncestryElevenM05",
    "audit_examples": 1,
    "audit_arguments": 10,
    "source_queries": [
      "Direct196Nongrowth.KFourUnitFourZeroThirdEarlierStepActual.actual_source_nine_one_more_step"
    ],
    "audit_queries": [
      "Direct196Nongrowth.KFourUnitFourZeroThirdEarlierStepActual.actual_source_nine_one_more_step"
    ]
  },
  {
    "module": "P196.Direct196Nongrowth.KFourUnitFourZeroThirdOlderForkCore",
    "source_git_blob": "40b8efc2c52b38f95f06b978b46a22f2a89b725a",
    "audit_git_blob": "b8ffc20735b52518de1da96d7312e35820447a8c",
    "imports": [
      "P196.Direct196Nongrowth.KFourUnitFourThreeFourTenAncestryCore"
    ],
    "audit_module": "ImportedAudits.Root949AncestryElevenM06",
    "audit_examples": 2,
    "audit_arguments": 24,
    "source_queries": [
      "Direct196Nongrowth.KFourUnitFourZeroThirdOlderForkCore.outer_three_zero_two_predecessor_ports",
      "Direct196Nongrowth.KFourUnitFourZeroThirdOlderForkCore.two_step_outer_three_zero_two_fork"
    ],
    "audit_queries": [
      "Direct196Nongrowth.KFourUnitFourZeroThirdOlderForkCore.outer_three_zero_two_predecessor_ports",
      "Direct196Nongrowth.KFourUnitFourZeroThirdOlderForkCore.two_step_outer_three_zero_two_fork"
    ]
  },
  {
    "module": "P196.Direct196Nongrowth.KFourUnitFourZeroThirdOlderForkActual",
    "source_git_blob": "00481bf8dd894763d60f94854e2515c5c63933c2",
    "audit_git_blob": "8e705553431cbea18a11779a25bd894a6977a3c9",
    "imports": [
      "P196.Direct196Nongrowth.KFourUnitFourZeroThirdOlderForkCore",
      "P196.Direct196Nongrowth.KFourUnitFourZeroThirdEarlierStepActual"
    ],
    "audit_module": "ImportedAudits.Root949AncestryElevenM07",
    "audit_examples": 1,
    "audit_arguments": 10,
    "source_queries": [
      "Direct196Nongrowth.KFourUnitFourZeroThirdOlderForkActual.actual_source_nine_older_fork"
    ],
    "audit_queries": [
      "Direct196Nongrowth.KFourUnitFourZeroThirdOlderForkActual.actual_source_nine_older_fork"
    ]
  },
  {
    "module": "P196.Direct196Nongrowth.KFourUnitFourThreeTwoAncestryCore",
    "source_git_blob": "d498e0aeb0c83a89a439b84837e550cc3a2f40fa",
    "audit_git_blob": "0e761d02879cca7d3b13ca26e7ac03ee4a2fcd2e",
    "imports": [
      "P196.Direct196Nongrowth.KFourUnitFourZeroThirdOlderForkCore"
    ],
    "audit_module": "ImportedAudits.Root949AncestryElevenM08",
    "audit_examples": 3,
    "audit_arguments": 55,
    "source_queries": [
      "Direct196Nongrowth.KFourUnitFourThreeTwoAncestryCore.two_step_three_two_third_lower",
      "Direct196Nongrowth.KFourUnitFourThreeTwoAncestryCore.two_step_twelve_nine_backward_return",
      "Direct196Nongrowth.KFourUnitFourThreeTwoAncestryCore.five_step_three_two_impossible"
    ],
    "audit_queries": [
      "Direct196Nongrowth.KFourUnitFourThreeTwoAncestryCore.two_step_three_two_third_lower",
      "Direct196Nongrowth.KFourUnitFourThreeTwoAncestryCore.two_step_twelve_nine_backward_return",
      "Direct196Nongrowth.KFourUnitFourThreeTwoAncestryCore.five_step_three_two_impossible"
    ]
  },
  {
    "module": "P196.Direct196Nongrowth.KFourUnitFourZeroThirdOlderSecondZeroActual",
    "source_git_blob": "d305c892f7af9dc959d179b3c7ce481b6e23cc34",
    "audit_git_blob": "af60cfe540bd32d90f7324e4461b93a2fabe59c1",
    "imports": [
      "P196.Direct196Nongrowth.KFourUnitFourThreeTwoAncestryCore",
      "P196.Direct196Nongrowth.KFourUnitFourZeroThirdOlderForkActual"
    ],
    "audit_module": "ImportedAudits.Root949AncestryElevenM09",
    "audit_examples": 1,
    "audit_arguments": 10,
    "source_queries": [
      "Direct196Nongrowth.KFourUnitFourZeroThirdOlderSecondZeroActual.actual_source_nine_older_second_zero"
    ],
    "audit_queries": [
      "Direct196Nongrowth.KFourUnitFourZeroThirdOlderSecondZeroActual.actual_source_nine_older_second_zero"
    ]
  },
  {
    "module": "P196.Direct196Nongrowth.KFourUnitFourOneTenAncestryCore",
    "source_git_blob": "fff126c749831eaba62f12d3a8c8621bcb92d12d",
    "audit_git_blob": "4be33f61f6e5ef73555c6e50719ae3456ce7f92c",
    "imports": [
      "P196.Direct196Nongrowth.KFourUnitFourZeroThirdOlderForkCore",
      "P196.Direct196Nongrowth.KFourUnitFourZeroThirdEarlierStepCore"
    ],
    "audit_module": "ImportedAudits.Root949AncestryElevenM10",
    "audit_examples": 2,
    "audit_arguments": 39,
    "source_queries": [
      "Direct196Nongrowth.KFourUnitFourOneTenAncestryCore.one_ten_image_source_lower",
      "Direct196Nongrowth.KFourUnitFourOneTenAncestryCore.five_step_fixed_nine_zero_impossible"
    ],
    "audit_queries": [
      "Direct196Nongrowth.KFourUnitFourOneTenAncestryCore.one_ten_image_source_lower",
      "Direct196Nongrowth.KFourUnitFourOneTenAncestryCore.five_step_fixed_nine_zero_impossible"
    ]
  },
  {
    "module": "P196.Direct196Nongrowth.KFourUnitFourZeroThirdSourceImpossibleActual",
    "source_git_blob": "f10eb19a6ba7c2804fffe1e62234709ccf9b3e72",
    "audit_git_blob": "2586a87c0238e25b4387484b1b20be1c62d2ca9f",
    "imports": [
      "P196.Direct196Nongrowth.KFourUnitFourOneTenAncestryCore",
      "P196.Direct196Nongrowth.KFourUnitFourZeroThirdOlderSecondZeroActual"
    ],
    "audit_module": "ImportedAudits.Root949AncestryElevenM11",
    "audit_examples": 2,
    "audit_arguments": 20,
    "source_queries": [
      "Direct196Nongrowth.KFourUnitFourZeroThirdSourceImpossibleActual.actual_source_nine_one_ten_obstruction",
      "Direct196Nongrowth.KFourUnitFourZeroThirdSourceImpossibleActual.actual_six_nine_zero_source_impossible"
    ],
    "audit_queries": [
      "Direct196Nongrowth.KFourUnitFourZeroThirdSourceImpossibleActual.actual_source_nine_one_ten_obstruction",
      "Direct196Nongrowth.KFourUnitFourZeroThirdSourceImpossibleActual.actual_six_nine_zero_source_impossible"
    ]
  }
]''')
FIXED_PROVIDER_BINDINGS = json.loads(r'''[
  [
    "P196.Foundations.LychrelDigitSums",
    "lean",
    218799,
    "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",
    "8a865176625283648a8a20dd2411ed77670eb0a2"
  ],
  [
    "P196.Foundations.LychrelDigitSums",
    "olean",
    13922984,
    "a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4",
    "63f80c5d3211e3835241337b7622593246519fb3"
  ],
  [
    "P196.Agent104P620Witness.PalindromeBridge",
    "olean",
    194472,
    "9dd932cb8bd3371a40736759050e85dcc96438fbc44c34623de628d476980890",
    "9020e039adf586a44ef3e9332b7177c2957fda67"
  ],
  [
    "P196.Agent104P620Witness.PalindromeBridge",
    "lean",
    7688,
    "67810ebba4444aaa82bfe4824fe761ab39bcbecc2586c7f31cfe045c99810ea8",
    "0d9ed78cb9e12252b4e6564e61e362d4a36b5f81"
  ],
  [
    "P196.Direct196Nongrowth.KFourUnitFourPreviousImageCore",
    "lean",
    21854,
    "7efe4d6a3c3b67cb0ad5c3d9399f3492cd2ec35b284657cd1ae9a87d4eff4288",
    "25eb631f4cbfffa8a7d4340eba0bd1862b5f30d9"
  ],
  [
    "P196.Direct196Nongrowth.KFourUnitFourPreviousImageCore",
    "olean",
    2174808,
    "844cd6136b657483c6860c34db317d1baa11e569303846e105f4efc18cfdddc1",
    "9bd2e728f34f5eb1bce9faa4fd424fa350e95822"
  ],
  [
    "P196.Direct196Nongrowth.KFourUnitFourPreviousImageCore",
    "ilean",
    78122,
    "96a9e9f92c39afb144b921c0e62419f7201d21cfe11878b409ee116021739d26",
    "6ddbbaf584a73ea33092551566fd59e061cb3405"
  ],
  [
    "P196.Direct196Nongrowth.KFourUnitFourZeroThirdAncestryCore",
    "lean",
    9920,
    "0d15c3bd1f48500671b58b0e75db22b5f77f1455121971ca7c5848ce833f0002",
    "442f8c2c194f2d1b1d16d46bb0dc0da7a49c74d6"
  ],
  [
    "P196.Direct196Nongrowth.KFourUnitFourZeroThirdAncestryCore",
    "olean",
    1497336,
    "b625137815ba306e77b9d87793507e789643b929a1c383aa0736d9bdb1d87896",
    "5d1a1021d68656984c7a809e45c8512b344a1cba"
  ],
  [
    "P196.Direct196Nongrowth.KFourUnitFourZeroThirdAncestryCore",
    "ilean",
    43547,
    "5863a887ff3a22ac3123870b41dae54db383c0508cb79650fdc54d0753c0245c",
    "7fae5387c45e811094853cf94426134a7c505d18"
  ],
  [
    "P196.Direct196Nongrowth.KFourUnitFourThreeFourTenAncestryCore",
    "lean",
    13728,
    "9bc6c333f8ce4c67449a7cefdbf9b4df81decc245494832b672bb6ff317f2418",
    "487e22b6809fa8e9d88699d275642de111904fd2"
  ],
  [
    "P196.Direct196Nongrowth.KFourUnitFourThreeFourTenAncestryCore",
    "olean",
    1951800,
    "5c05ac1a0f22f5d86becbe440c8a19f89cdd116b6c7fe6e23412c4650ad5f7dd",
    "20e84d97924b2f6a0110a8ed38df01142a6da04b"
  ],
  [
    "P196.Direct196Nongrowth.KFourUnitFourThreeFourTenAncestryCore",
    "ilean",
    60912,
    "6551570da6c1b17ac0a8374efec810258ffdf784f78b20971a5048b9602ee13c",
    "d482e4cd63d7e01497ccc32fbe20e163a7a554bd"
  ],
  [
    "P196.Direct196Nongrowth.KFourUnitFourThreeFourTenSourceActual",
    "lean",
    2551,
    "4da4e4e4038101228d539225f4e5f2067d0d9d898473827e95361039800c9beb",
    "0a25226e7c750935d5df90651cd82f22457a3bf2"
  ],
  [
    "P196.Direct196Nongrowth.KFourUnitFourThreeFourTenSourceActual",
    "olean",
    184512,
    "573e36af23598a912096c5416a6a4df6e182a64eaaa87648555a05e81094e7e5",
    "e64839faca6cf04ca786e86ecb4101983641b694"
  ],
  [
    "P196.Direct196Nongrowth.KFourUnitFourThreeFourTenSourceActual",
    "ilean",
    8576,
    "fcadb9024fe8cb11ef704982132de96c51419ba324a8b95615453e91e3c259e9",
    "b8fae333db83e8aefce055b5a84a18e32cbc8102"
  ],
  [
    "P196.Direct196Nongrowth.KFourUnitFourZeroThirdSourceNineCore",
    "lean",
    5351,
    "5405364217f9e87e894195a902c47d0a8774af1817c0357620ed7d8a6b266dd8",
    "841e0043b32d275f4d3698e422e07e14990f81f2"
  ],
  [
    "P196.Direct196Nongrowth.KFourUnitFourZeroThirdSourceNineCore",
    "olean",
    368248,
    "392de26b6011aa097d7e9044144de87e0b38d6fcb3fe07516778707986f12e1c",
    "60084203c05a2b5b59cba86908f66f6b40ced221"
  ],
  [
    "P196.Direct196Nongrowth.KFourUnitFourZeroThirdSourceNineCore",
    "ilean",
    14915,
    "3d7dd3510769e32236afce7231ee1907e811ff54d1658242b7fb7f2cb110d0a0",
    "1b1a37b1aff61c03279459ad086760dae49c95dc"
  ],
  [
    "P196.Direct196Nongrowth.KFourUnitFourZeroThirdSourceNineActual",
    "lean",
    2781,
    "5a52f9262b9bea26b70190a04cef25ef53cc5dd83237452f70fc9858e73b0641",
    "cd97e4b2a38325cc23e449b06932c51c105dd07d"
  ],
  [
    "P196.Direct196Nongrowth.KFourUnitFourZeroThirdSourceNineActual",
    "olean",
    121544,
    "cfce8ad47183c0c154cb9a80a85e35d133afbfb0cd85215479aafff2f1fb8a7d",
    "8b0dd9ee2b5fbf72e5e275702785c38124f13af4"
  ],
  [
    "P196.Direct196Nongrowth.KFourUnitFourZeroThirdSourceNineActual",
    "ilean",
    11837,
    "cd84a3029ff7ffab0bdc55256e91a023af4807e0604d742b457d9a3c5f6cc050",
    "60286cd59f87ade4f243c2924c1341cb2cc0666d"
  ]
]''')
FIXED_PREFIX_ADMISSIONS = json.loads(r'''{
  "P196.Direct196Nongrowth.KFourUnitFourThreeFourTenSourceActual": "72f8db27fbe86a3486d337a70a04d0c19e51b65c",
  "P196.Direct196Nongrowth.KFourUnitFourZeroThirdSourceNineCore": "9cf3dca7a095af5c020f2331f0a1f8088df04c84",
  "P196.Direct196Nongrowth.KFourUnitFourZeroThirdSourceNineActual": "eda4628cfb516d9ca436f3b6039c2d9f236644c9"
}''')
FIXED_LIMITS = json.loads(r'''{
  "whole_seconds": 539.5375682709999,
  "reserve_seconds": 30,
  "proof_stage_wall_seconds": 180,
  "proof_cpu_seconds": 180,
  "tooling_wall_seconds": 240,
  "rss_bytes": 3221225472,
  "address_space_bytes": 8589934592,
  "stack_bytes": 67108864,
  "output_bytes": 8388608,
  "threads": 1
}''')
PRIOR_ENCLOSING_SECONDS = 180.46243172900006
CUMULATIVE_ENCLOSING_CAP = 720
CHUNK = 1024 * 1024

class WholeDeadline(BaseException):
    pass

def require(value, message):
    if not value:
        raise RuntimeError(message)

def sha_bytes(raw):
    return hashlib.sha256(raw).hexdigest()

def identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}

def check(raw, expected, label):
    got = identity(raw)
    for key in ("bytes", "sha256", "git_blob"):
        if key in expected:
            require(got[key] == expected[key], "Identity mismatch: " + label + ":" + key)
    return got

def write_exact(path, raw, mode=0o644):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
    path.chmod(mode)

def json_bytes(value):
    return (json.dumps(value, sort_keys=True, indent=2) + "\n").encode()

def atomic_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    temp = path.with_name(path.name + ".partial")
    with temp.open("wb") as stream:
        stream.write(json_bytes(value))
        stream.flush()
        os.fsync(stream.fileno())
    os.replace(temp, path)

def unique_json(raw):
    def pairs(items):
        result = {}
        for key, value in items:
            require(key not in result, "Duplicate JSON key")
            result[key] = value
        return result
    return json.loads(raw, object_pairs_hook=pairs)

def fingerprint(path):
    require(path.is_file() and not path.is_symlink(), "Missing regular file: " + str(path))
    before = path.stat()
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for part in iter(lambda: stream.read(CHUNK), b""):
            digest.update(part)
    after = path.stat()
    require((before.st_size, before.st_mtime_ns, before.st_ino) ==
            (after.st_size, after.st_mtime_ns, after.st_ino), "Changed file during read")
    return {"bytes": after.st_size, "sha256": digest.hexdigest(),
            "permissions": after.st_mode & 0o777}

def proc_group_rss(pgid):
    total = 0
    for path in Path("/proc").glob("[0-9]*/stat"):
        try:
            raw = path.read_text()
            fields = raw[raw.rfind(")") + 2:].split()
            if int(fields[2]) == pgid:
                total += int(fields[21]) * os.sysconf("SC_PAGE_SIZE")
        except (OSError, ValueError, IndexError):
            pass
    return total

def proc_group_members(pgid):
    members = []
    for path in Path("/proc").glob("[0-9]*/stat"):
        try:
            text = path.read_text()
            fields = text[text.rfind(")") + 2:].split()
            if int(fields[2]) == pgid:
                members.append(int(path.parent.name))
        except (OSError, ValueError, IndexError):
            pass
    return members

def stop_group(pgid):
    for sig in (signal.SIGTERM, signal.SIGKILL):
        try:
            os.killpg(pgid, sig)
        except ProcessLookupError:
            return
        time.sleep(0.1)

def validate_fixed_batch(manifest, activation):
    require(manifest["task"] == {"taskId": TASK, "owner": "bowen", "agentNumber": 949},
            "Wrong fixed batch task")
    require(manifest["limits"] == FIXED_LIMITS, "Fixed batch resource limits changed")
    require(manifest["prior_controller_seconds"] == PRIOR_ENCLOSING_SECONDS and
            manifest["cumulative_controller_cap_seconds"] == CUMULATIVE_ENCLOSING_CAP,
            "Historical charge or cumulative allowance changed")
    require(manifest["provider_compile_replay"] == 0 and
            manifest["heartbeats_override"] is None, "Provider action or heartbeat override requested")
    fixed = []
    for spec in manifest["targets"]:
        fixed.append({"module": spec["module"], "source_git_blob": spec["source"]["git_blob"],
                      "audit_git_blob": spec["audit"]["git_blob"], "imports": spec["imports"],
                      "audit_module": spec["audit_module"], "audit_examples": spec["audit_examples"],
                      "audit_arguments": spec["audit_arguments"],
                      "source_queries": spec["source_queries"], "audit_queries": spec["audit_queries"]})
    require(fixed == FIXED_TARGETS, "Fixed eight-module continuation source/audit contract changed")
    require(manifest["source"] == manifest["targets"][-1]["source"] and
            manifest["audit"] == manifest["targets"][-1]["audit"], "Terminal target pin changed")
    provider_bindings = [[r["module"], r["extension"], r["expected"]["bytes"],
                          r["expected"]["sha256"], r["expected"]["git_blob"]]
                         for r in manifest["provider_routes"]]
    require(provider_bindings == FIXED_PROVIDER_BINDINGS, "Accepted provider byte closure changed")
    require(manifest["core_admission"] == "7e29b818a2f782778f8f36aa7796e2873a8061df",
            "Repaired core admission not selected")
    require(manifest["prefix_admissions"] == FIXED_PREFIX_ADMISSIONS and
            activation["prefix_admissions"] == FIXED_PREFIX_ADMISSIONS,
            "Exact original prefix admissions not bound")
    require(all(r.get("original_admission") == FIXED_PREFIX_ADMISSIONS[r["module"]]
                for r in manifest["provider_routes"] if r["module"] in FIXED_PREFIX_ADMISSIONS),
            "Restored prefix provider admission changed")
    require(activation["target_bindings"] == fixed and
            activation["provider_bindings"] == provider_bindings,
            "Current activation does not bind the exact batch and accepted providers")
    require(activation["prior_controller_seconds"] == PRIOR_ENCLOSING_SECONDS and
            activation["remaining_controller_seconds"] == FIXED_LIMITS["whole_seconds"] and
            activation["cumulative_controller_cap_seconds"] == CUMULATIVE_ENCLOSING_CAP,
            "Current authority omits retained accounting")
    require(activation["expected_proof_stages"] == 24, "Wrong fixed batch stage count")
    require(manifest["failure_policy"] == "STOP_BATCH_ON_FIRST_FAILED_OR_UNKNOWN",
            "Implicit retry or dependent reuse requested")


class Run:
    def __init__(self, root, manifest, activation, activation_identity):
        self.root, self.manifest, self.activation = root, manifest, activation
        self.work, self.evidence = root / "work", root / "evidence"
        self.work.mkdir(parents=True, exist_ok=False)
        self.evidence.mkdir(exist_ok=False)
        self.start_ns = time.monotonic_ns()
        self.deadline_fired = False
        self.cpu = min(os.sched_getaffinity(0))
        self.runtime_records, self.protected, self.products = [], [], []
        self.input_pins, self.compiled_target, self.compiled_pin = {}, None, None
        self.activation_identity = activation_identity
        self.budget_start_ns = self.start_ns
        self.bootstrap_restore = None
        self.current_process = None
        self.report = {"schema": "P196_ROOT949_ANCESTRY8_CONTINUATION_NATIVE_RESULT_V1",
          "status": "PREPARING", "module": MODULE, "task": activation["live_claim"],
          "github": {k: os.environ.get(k) for k in
            ("GITHUB_SHA", "GITHUB_REF_NAME", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_REPOSITORY")},
          "source": manifest["source"], "audit": manifest["audit"],
          "stages": [], "downloads": [], "proof_invocations_started": 0,
          "provider_compile_replay": 0, "allowed_axioms": sorted(ALLOWED_AXIOMS),
          "limits": manifest["limits"], "native_acceptance": False}
        self.save()

    def save(self):
        self.report["elapsed_seconds"] = (time.monotonic_ns() - self.start_ns) / 1e9
        self.report["budget_elapsed_seconds"] = (time.monotonic_ns() - self.budget_start_ns) / 1e9
        self.report["prior_enclosing_seconds"] = self.manifest["prior_controller_seconds"]
        self.report["cumulative_enclosing_observed_seconds"] = (
            self.manifest["prior_controller_seconds"] + self.report["budget_elapsed_seconds"])
        atomic_json(self.evidence / "RESULT.json", self.report)

    def remaining(self):
        return self.manifest["limits"]["whole_seconds"] - (time.monotonic_ns() - self.budget_start_ns) / 1e9

    def check_deadline(self):
        if self.deadline_fired or self.remaining() <= 0:
            self.deadline_fired = True
            raise WholeDeadline("Absolute whole controller deadline")

    def authority(self):
        self.check_deadline()
        claim = self.activation["live_claim"]
        require(claim["agentNumber"] == 949 and claim["owner"] == "bowen", "Wrong principal")
        require(claim["taskId"] == TASK and claim["status"] == "active", "Wrong live claim")
        require(claim["fence"] == self.activation["fence"], "Wrong fence")
        require(time.time() * 1000 < claim["expiresAt"], "Captured authority expired")
        require(self.activation["status"] == "AUTHORIZED_ONE_NATIVE_RUN", "Inactive authorization")
        require(self.activation["module"] == MODULE, "Wrong target module")
        require(os.environ["GITHUB_REPOSITORY"] == REPO, "Wrong repository")
        require(os.environ["GITHUB_REF_NAME"] == BRANCH, "Wrong branch")
        require(os.environ["GITHUB_RUN_ATTEMPT"] == "1", "Rerun requires fresh authority")
        require(str(self.activation["run_id"]) == os.environ["GITHUB_RUN_ID"], "Wrong exact run")
        require(self.activation["run_attempt"] == 1, "Wrong bound attempt")
        require(self.activation["expected_head_sha"] == os.environ["GITHUB_SHA"], "Wrong bound head")
        require(self.remaining() > self.manifest["limits"]["reserve_seconds"], "No remaining budget")


    def download(self, url, path, expected):
        self.authority()
        require(url.startswith(("https://raw.githubusercontent.com/", "https://github.com/leanprover/",
                                "https://codeload.github.com/leanprover/")), "Unexpected download origin")
        path.parent.mkdir(parents=True, exist_ok=True)
        digest = hashlib.sha256()
        git = hashlib.sha1(b"blob " + str(expected["bytes"]).encode() + b"\0")
        count, start = 0, time.monotonic_ns()
        request = urllib.request.Request(url, headers={"User-Agent": "P196-Root949-Native3410"})
        with urllib.request.urlopen(request, timeout=20) as response, path.open("xb") as stream:
            while True:
                self.authority()
                part = response.read(CHUNK)
                if not part:
                    break
                count += len(part)
                require(count <= expected["bytes"], "Download exceeds pinned size")
                stream.write(part)
                digest.update(part)
                git.update(part)
            stream.flush()
            os.fsync(stream.fileno())
        got = {"bytes": count, "sha256": digest.hexdigest(), "git_blob": git.hexdigest()}
        for key in ("bytes", "sha256", "git_blob"):
            if key in expected:
                require(got[key] == expected[key], "Download identity mismatch: " + str(path.name))
        self.report["downloads"].append({"url": url, **got,
            "seconds": (time.monotonic_ns() - start) / 1e9})
        self.save()
        return got

    def environment(self, toolchain, objects):
        env = {key: os.environ[key] for key in ("HOME", "LANG", "LC_ALL", "TMPDIR", "TZ")
               if key in os.environ}
        env.update({"PATH": str(toolchain / "bin") + ":/usr/bin:/bin",
                    "LEAN_PATH": str(objects) + ":" + str(toolchain / "lib/lean"),
                    "LEAN_SYSROOT": str(toolchain), "LD_LIBRARY_PATH": str(toolchain / "lib/lean"),
                    "LEAN_NUM_THREADS": "1", "NO_COLOR": "1", "TERM": "dumb",
                    "MAKEFLAGS": "-j1", "CMAKE_BUILD_PARALLEL_LEVEL": "1"})
        return env

    def stage(self, name, argv, cwd, env, proof=False, query=False, protected=(), expected_queries=None):
        self.authority()
        limits = self.manifest["limits"]
        if proof:
            require(all(fingerprint(Path(p)) == pin for p, pin in self.input_pins.items()),
                    "Source/provider changed before proof stage")
        before = {str(p): fingerprint(p) for p in protected}
        cap = limits["proof_stage_wall_seconds"] if proof else limits["tooling_wall_seconds"]
        cap = min(cap, self.remaining() - limits["reserve_seconds"])
        require(cap >= 2, "Insufficient stage budget")
        cpu_cap = limits["proof_cpu_seconds"] if proof else limits["tooling_wall_seconds"]
        row = {"name": name, "argv": argv, "cwd": str(cwd), "proof": proof,
               "started": False, "returncode": None, "status": "PREPARED",
               "wall_cap_seconds": cap, "cpu_cap_seconds": cpu_cap,
               "cpu": self.cpu, "child_umask": "0022", "peak_group_rss": 0, "limit_reason": None,
               "protected_before": before, "process_group_members_after": None}
        self.report["stages"].append(row)
        self.save()
        stdout_path, stderr_path = self.evidence / (name + ".stdout"), self.evidence / (name + ".stderr")
        def child_limits():
            os.umask(0o022)
            os.sched_setaffinity(0, {self.cpu})
            resource.setrlimit(resource.RLIMIT_AS, (limits["address_space_bytes"],) * 2)
            resource.setrlimit(resource.RLIMIT_STACK, (limits["stack_bytes"],) * 2)
            resource.setrlimit(resource.RLIMIT_CPU, (int(cpu_cap), int(cpu_cap) + 1))
            size = 64 * CHUNK if proof else 512 * CHUNK
            resource.setrlimit(resource.RLIMIT_FSIZE, (size, size))
        proc, start_ns, end_ns, stage_error = None, None, None, None
        usage_before = resource.getrusage(resource.RUSAGE_CHILDREN)
        try:
            with stdout_path.open("xb") as out, stderr_path.open("xb") as err:
                self.authority()
                cap = min(cap, self.remaining() - limits["reserve_seconds"])
                require(cap >= 2, "Insufficient budget at process entry")
                row["wall_cap_seconds"] = cap
                start_ns = time.monotonic_ns()
                row["started_unix_ns"] = time.time_ns()
                row["started_utc"] = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
                row["launch_state"] = "DURABLE_LAUNCH_INTENT"
                row["launch_intent_unix_ns"] = time.time_ns()
                self.save()
                self.authority()
                proc = subprocess.Popen(argv, cwd=str(cwd), env=env, stdin=subprocess.DEVNULL,
                    stdout=out, stderr=err, start_new_session=True, preexec_fn=child_limits)
                row["launch_state"] = "PID_OBSERVED"
                row["spawn_observed_unix_ns"] = time.time_ns()
                self.current_process = proc
                row.update({"started": True, "pid": proc.pid, "pgid": proc.pid, "status": "RUNNING"})
                if proof:
                    self.report["proof_invocations_started"] += 1
                self.save()
                while proc.poll() is None:
                    elapsed = (time.monotonic_ns() - start_ns) / 1e9
                    rss = proc_group_rss(proc.pid)
                    row["peak_group_rss"] = max(row["peak_group_rss"], rss)
                    reason = None
                    if elapsed >= cap:
                        reason = "STAGE_WALL_LIMIT"
                    elif rss > limits["rss_bytes"]:
                        reason = "GROUP_RSS_LIMIT"
                    elif stdout_path.stat().st_size + stderr_path.stat().st_size > limits["output_bytes"]:
                        reason = "OUTPUT_LIMIT"
                    elif time.time() * 1000 >= self.activation["live_claim"]["expiresAt"]:
                        reason = "CAPTURED_AUTHORITY_EXPIRED"
                    if reason:
                        row["limit_reason"] = reason
                        stop_group(proc.pid)
                        break
                    time.sleep(0.05)
                row["returncode"] = proc.wait(timeout=3)
        except BaseException as error:
            stage_error = error
            row["exception"] = type(error).__name__ + ":" + str(error)
        finally:
            end_ns = time.monotonic_ns()
            row["ended_unix_ns"] = time.time_ns()
            row["ended_utc"] = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
            row["elapsed_seconds"] = 0 if start_ns is None else (end_ns - start_ns) / 1e9
            cleanup_ns = time.monotonic_ns()
            if proc is not None:
                row["group_members_before_cleanup"] = proc_group_members(proc.pid)
                if proc.poll() is None or row["group_members_before_cleanup"]:
                    stop_group(proc.pid)
                try:
                    row["returncode"] = proc.wait(timeout=3)
                except subprocess.TimeoutExpired:
                    row["cleanup_failed"] = True
                row["process_group_members_after"] = proc_group_members(proc.pid)
                if row["process_group_members_after"]:
                    row["cleanup_failed"] = True
            elif row.get("launch_state") == "DURABLE_LAUNCH_INTENT":
                row["launch_state"] = "UNKNOWN_NO_RETURNED_PID"
                row["started"] = None
                row["process_group_members_after"] = None
                row["cleanup_failed"] = True
                self.report.setdefault("unknown_launches", []).append(name)
            else:
                row["launch_state"] = "NOT_ENTERED"
                row["process_group_members_after"] = []
            row["cleanup_seconds"] = (time.monotonic_ns() - cleanup_ns) / 1e9
            self.current_process = None
            usage_after = resource.getrusage(resource.RUSAGE_CHILDREN)
            row["cpu_seconds"] = ((usage_after.ru_utime + usage_after.ru_stime) -
                                  (usage_before.ru_utime + usage_before.ru_stime))
            row["reaped_children_peak_rss_bytes"] = usage_after.ru_maxrss * 1024
            row["raw_log_paths"] = [str(stdout_path), str(stderr_path)]
            if self.deadline_fired:
                row["status"] = "WHOLE_DEADLINE_REACHED"
                raise WholeDeadline("Deadline reached during stage: " + name)
            outputs = [p.read_bytes() if p.exists() else b"" for p in (stdout_path, stderr_path)]
            for key, raw in zip(("stdout", "stderr"), outputs):
                row[key + "_identity"] = identity(raw)
                row[key + "_inline_complete"] = len(raw) <= limits["output_bytes"]
                try:
                    row[key] = raw.decode("utf-8", errors="strict") if row[key + "_inline_complete"] else ""
                except UnicodeDecodeError:
                    row[key] = ""
                    row[key + "_utf8_error"] = True
            violations = []
            if sum(map(len, outputs)) > limits["output_bytes"]:
                violations.append("FINAL_OUTPUT_LIMIT")
            if row["elapsed_seconds"] > cap:
                violations.append("FINAL_WALL_LIMIT")
            if row["cpu_seconds"] > cpu_cap:
                violations.append("FINAL_CPU_LIMIT")
            if row["reaped_children_peak_rss_bytes"] > limits["rss_bytes"]:
                violations.append("FINAL_REAPED_RSS_LIMIT")
            if row["ended_unix_ns"] >= self.activation["live_claim"]["expiresAt"] * 1000000:
                violations.append("FINAL_AUTHORITY_EXPIRED")
            row["final_limit_violations"] = violations
            if violations and row["limit_reason"] is None:
                row["limit_reason"] = violations[0]
            try:
                row["protected_after"] = {str(p): fingerprint(p) for p in protected}
                row["protected_unchanged"] = row["protected_after"] == before
            except WholeDeadline:
                raise
            except Exception as error:
                row["protected_unchanged"] = False
                row["integrity_exception"] = str(error)
            row["status"] = "TERMINAL_PENDING_VALIDATION"
            self.save()
        try:
            if stage_error is not None:
                raise stage_error
            require(row["started"] and row["returncode"] == 0 and row["limit_reason"] is None,
                    "Stage failed: " + name)
            require(not row.get("cleanup_failed") and not row["process_group_members_after"],
                    "Stage process group not vacant")
            require(row["protected_unchanged"], "Stage input changed")
            require(not row.get("stdout_utf8_error") and not row.get("stderr_utf8_error"),
                    "Non-UTF8 stage output")
            if query:
                require(isinstance(expected_queries, list) and expected_queries,
                        "Missing exact per-stage query inventory")
                row["queries"] = parse_queries((row["stdout"] + row["stderr"]).encode(),
                                              [("axioms", symbol) for symbol in expected_queries])
            row["status"] = "PASS"
            self.save()
        except BaseException as error:
            row["status"] = "FAILED"
            row["validation_failure"] = type(error).__name__ + ":" + str(error)
            self.save()
            raise

    def public_blob(self, sha, path, expected):
        self.authority()
        require(re.fullmatch(r"[0-9a-f]{40}", sha) is not None, "Invalid blob identity")
        url = "https://api.github.com/repos/" + REPO + "/git/blobs/" + sha
        request = urllib.request.Request(url, headers={"User-Agent": "P196-Root949-Native3410"})
        with urllib.request.urlopen(request, timeout=20) as response:
            encoded = response.read(CHUNK + 1)
        require(len(encoded) <= CHUNK, "Blob JSON too large")
        value = unique_json(encoded)
        require(value["sha"] == sha and value["encoding"] == "base64", "Wrong blob response")
        raw = base64.b64decode("".join(value["content"].split()), validate=True)
        got = check(raw, expected, "Fixed input: " + path.name)
        write_exact(path, raw, 0o444)
        self.report["downloads"].append({"url": url, "decoded": got})
        self.save()


    def bind_bootstrap_restoration_budget(self):
        required = [r for r in self.manifest["provider_routes"]
                    if r["transport"]["kind"] == "original_GitHub_Actions_zip_member"]
        if not required:
            return
        require(len(required) == 1, "Unexpected artifact restoration scope")
        receipt_path = self.root.parent / (self.root.name + "-bootstrap") / "PALINDROME_RESTORE.json"
        require(receipt_path.is_file() and not receipt_path.is_symlink(),
                "Pinned artifact restoration receipt absent")
        raw = receipt_path.read_bytes()
        value = unique_json(raw)
        require(value["status"] == "RESTORED_EXACT_ORIGINAL_PROVIDER",
                "Artifact restoration was not successful")
        require(value["manifest"] == self.activation["manifest"] and
                value["activation"] == self.activation_identity and
                value["restorer"] == self.manifest["palindrome_bootstrap"],
                "Restoration belongs to different fixed inputs, restorer or authorization")
        require(value["run_id"] == os.environ["GITHUB_RUN_ID"] and
                value["run_attempt"] == 1 and value["head"] == os.environ["GITHUB_SHA"],
                "Restoration belongs to a different run")
        started, ended = value["started_monotonic_ns"], value["ended_monotonic_ns"]
        require(type(started) is int and type(ended) is int and
                0 < started <= ended <= self.start_ns,
                "Invalid same-host restoration charge interval")
        require(value["elapsed_seconds"] == (ended - started) / 1e9,
                "Restoration interval differs from its receipt")
        self.budget_start_ns = started
        self.bootstrap_restore = value
        self.report["bootstrap_restoration"] = {
            "receipt": identity(raw), "elapsed_seconds": value["elapsed_seconds"],
            "started_monotonic_ns": started, "ended_monotonic_ns": ended,
            "included_in_whole_budget": True, "additional_allowance": 0}
        write_exact(self.evidence / "PALINDROME_RESTORE.json", raw)
        self.check_deadline()
        require(self.remaining() > self.manifest["limits"]["reserve_seconds"],
                "Restoration exhausted the existing remaining allocation")
        signal.setitimer(signal.ITIMER_REAL, self.remaining())
        self.save()


    def raw_origin(self, origin, destination, expected):
        require(isinstance(origin, dict) and
                re.fullmatch(r"[0-9a-f]{40}", origin.get("commit", "")) is not None,
                "Missing immutable raw-file commit")
        relative = PurePosixPath(origin["path"])
        require(not relative.is_absolute() and ".." not in relative.parts and
                str(relative) == origin["path"], "Unsafe immutable raw-file path")
        url = "https://raw.githubusercontent.com/" + REPO + "/" + origin["commit"] + "/" + str(relative)
        self.download(url, destination, expected)
        return destination.read_bytes()

    def decode_provider(self, encoded, expected, wrapper, compressed_expected=None):
        packed = base64.b64decode(b"".join(encoded.split()), validate=True)
        if compressed_expected is not None:
            check(packed, compressed_expected, "Pinned compressed provider")
        decoder = zlib.decompressobj(wrapper)
        raw = decoder.decompress(packed, expected["bytes"] + 1)
        require(decoder.eof and not decoder.unconsumed_tail and not decoder.unused_data,
                "Compressed provider is not one exact bounded stream")
        check(raw, expected, "Restored original provider")
        return raw

    def prepare_batch_inputs(self):
        m = self.manifest
        source_root, objects = self.work / "sources", self.work / "objects"
        source_root.mkdir()
        objects.mkdir()
        self.report["target_results"] = []
        for spec in m["targets"]:
            module = spec["module"]
            source = source_root / Path(*module.split(".")).with_suffix(".lean")
            audit = source_root / Path(*spec["audit_module"].split(".")).with_suffix(".lean")
            for kind, path in (("source", source), ("audit", audit)):
                if spec[kind + "_origin"] is None:
                    self.public_blob(spec[kind]["git_blob"], path, spec[kind])
                else:
                    self.raw_origin(spec[kind + "_origin"], path, spec[kind])
                path.chmod(0o444)
                write_exact(self.evidence / "inputs" /
                            Path(*module.split(".")) / (kind + ".lean"), path.read_bytes())
            require(re.findall(r"(?m)^import\s+(\S+)\s*$", source.read_text()) ==
                    spec["imports"], "Changed fixed target imports")
            require(re.findall(r"(?m)^import\s+(\S+)\s*$", audit.read_text()) == [module],
                    "Changed per-target audit import")
            require(len(re.findall(r"(?m)^example\b", audit.read_text())) ==
                    spec["audit_examples"], "Changed complete per-target audit")
            self.protected.extend((source, audit))
            self.report["target_results"].append({
                "module": module, "source": spec["source"], "audit": spec["audit"],
                "status": "NOT_ENTERED", "local_ack": None,
                "full_audit_examples": spec["audit_examples"],
                "full_audit_arguments": spec["audit_arguments"]})
        restored = []
        for index, route in enumerate(m["provider_routes"]):
            self.authority()
            module, extension = route["module"], route["extension"]
            destination = objects / Path(*module.split(".")).with_suffix("." + extension)
            transport, expected = route["transport"], route["expected"]
            kind = transport["kind"]
            cache = self.work / "provider_transports" / str(index)
            cache.mkdir(parents=True)
            if kind == "existing_Git_blob_UTF8":
                if transport.get("raw_origin") is None:
                    self.public_blob(expected["git_blob"], destination, expected)
                else:
                    self.raw_origin(transport["raw_origin"], destination, expected)
                raw = destination.read_bytes()
            elif kind == "existing_base64_gzip_parts":
                require([part["order"] for part in transport["parts"]] ==
                        list(range(1, 12)), "Foundation part order changed")
                parts = []
                for part in transport["parts"]:
                    pin = {"bytes": part["bytes"], "sha256": part["sha256"],
                           "git_blob": part["git_blob_sha1"]}
                    parts.append(self.raw_origin(
                        {"commit": part["commit"], "path": part["path"]},
                        cache / (str(part["order"]) + ".b64"), pin))
                packed_pin = dict(transport["compressed_object"])
                packed_pin["git_blob"] = packed_pin.pop("git_blob_sha1")
                raw = self.decode_provider(b"".join(parts), expected,
                                           16 + zlib.MAX_WBITS, packed_pin)
                write_exact(destination, raw, 0o444)
            elif kind == "exact_remote_encoded_record":
                encoded = self.raw_origin(transport["raw_origin"],
                                          cache / "original.zlib.b64",
                                          transport["encoded_identity"])
                raw = self.decode_provider(encoded, expected, zlib.MAX_WBITS)
                write_exact(destination, raw, 0o444)
            elif kind == "exact_base64_gzip_blob":
                encoded = self.raw_origin(transport["raw_origin"],
                                          cache / "original.gzip.b64", transport["carrier"])
                raw = self.decode_provider(encoded, expected, 16 + zlib.MAX_WBITS,
                                           transport["compressed_object"])
                write_exact(destination, raw, 0o444)
            elif kind == "original_GitHub_Actions_zip_member":
                require(self.bootstrap_restore is not None,
                        "Exact Palindrome restoration receipt missing")
                staged = self.root.parent / (self.root.name + "-bootstrap") / "RESTORED_PROVIDERS" / \
                         Path(*module.split(".")).with_suffix("." + extension)
                require(fingerprint(staged)["sha256"] == expected["sha256"],
                        "Bootstrap provider fingerprint changed")
                raw = staged.read_bytes()
                check(raw, expected, "Exact bootstrap-restored provider")
                require(self.bootstrap_restore["provider"] ==
                        {"module": module, "extension": extension, "expected": expected},
                        "Wrong restored provider receipt")
                require(self.bootstrap_restore["archive"] ==
                        {"artifact_id": transport["artifact_id"], "run_id": transport["run_id"],
                         "bytes": transport["archive_bytes"], "sha256": transport["archive_sha256"],
                         "member": transport["member"]}, "Wrong original artifact receipt")
                write_exact(destination, raw, 0o444)
            else:
                raise RuntimeError("Unknown selected provider transport")
            check(raw, expected, "Selected accepted provider")
            destination.chmod(0o444)
            if extension == "lean":
                actual_imports = re.findall(r"(?m)^import\s+(\S+)\s*$", raw.decode("utf-8"))
                require(actual_imports == m["provider_imports"][module],
                        "Accepted source import cone changed")
            self.protected.append(destination)
            restored.append({"module": module, "extension": extension,
                             "path": str(destination), "identity": identity(raw),
                             "mode": 0o444, "transport": transport,
                             "original_admission": route.get("original_admission"),
                             "compile_replay": 0})
        require(len(restored) == 22 and len({r["module"] for r in restored}) == 8,
                "Accepted provider closure changed")
        self.report["providers"] = restored
        self.input_pins = {str(p): fingerprint(p) for p in self.protected}
        self.save()
        return source_root, objects

    def execute_batch_stages(self, lean, checker, source_root, objects, env):
        ready = {r["module"] for r in self.manifest["provider_routes"]}
        strict = [str(lean), "-j1", "-s65536", "-DElab.async=false", "-DwarningAsError=true", "-DautoImplicit=false"]
        for index, spec in enumerate(self.manifest["targets"]):
            self.authority()
            module = spec["module"]
            require(set(spec["imports"]) <= ready, "Dependent blocked: required module has no three-gate ACK")
            row = self.report["target_results"][index]
            row["status"] = "ENTERING"
            prefix = "module" + str(index + 1).zfill(2)
            rel = Path(*module.split("."))
            target, ilean = objects / rel.with_suffix(".olean"), objects / rel.with_suffix(".ilean")
            audit_rel = Path(*spec["audit_module"].split(".")).with_suffix(".lean")
            audit_object = objects / audit_rel.with_suffix(".olean")
            target.parent.mkdir(parents=True, exist_ok=True)
            audit_object.parent.mkdir(parents=True, exist_ok=True)
            require(not any(p.exists() for p in (target, ilean, audit_object)),
                    "Target output already exists before its first compile")
            self.save()
            try:
                self.stage(prefix + "_proof01_compile",
                           [*strict, "-o", str(target), "-i", str(ilean), str(rel.with_suffix(".lean"))],
                           source_root, env, proof=True, query=True,
                           protected=self.protected, expected_queries=spec["source_queries"])
                pin = fingerprint(target)
                row["compiled_object"] = pin
                self.compiled_target, self.compiled_pin = target, pin
                self.products.extend((target, ilean))
                self.stage(prefix + "_proof02_default_replay", [str(checker), module],
                           source_root, env, proof=True, protected=[*self.protected, target])
                require(fingerprint(target) == pin, "Object changed after official replay")
                self.stage(prefix + "_proof03_full_audit",
                           [*strict, "-o", str(audit_object), str(audit_rel)],
                           source_root, env, proof=True, query=True,
                           protected=[*self.protected, target], expected_queries=spec["audit_queries"])
                require(fingerprint(target) == pin, "Object changed after imported audit")
                self.products.append(audit_object)
                stages = [s for s in self.report["stages"] if s["name"].startswith(prefix + "_")]
                require(len(stages) == 3 and all(s["status"] == "PASS" for s in stages),
                        "Module has no complete three-stage PASS")
                ack = {
                    "schema": "P196_ROOT949_LOCAL_BATCH_MODULE_ACK_V1",
                    "status": "THREE_GATES_PASS_NOT_ROOT_ADMISSION",
                    "module": module, "source": spec["source"], "audit": spec["audit"],
                    "task": self.activation["live_claim"], "github": self.report["github"],
                    "manifest": self.activation["manifest"], "runner": self.activation["runner"],
                    "prior_controller_seconds": self.manifest["prior_controller_seconds"],
                    "current_budget_elapsed_seconds": (time.monotonic_ns() - self.budget_start_ns) / 1e9,
                    "stage_records": stages,
                    "products": [{"relative_path": str(p.relative_to(objects)),
                                  **identity(p.read_bytes())} for p in (target, ilean, audit_object)],
                    "same_object_after_replay_and_audit": True, "provider_compile_replay": 0}
                ack_raw = json_bytes(ack)
                ack_path = self.evidence / "module_acks" / (prefix + ".json")
                write_exact(ack_path, ack_raw)
                require(ack_path.read_bytes() == ack_raw, "Module ACK literal readback failed")
                row["local_ack"] = {"relative_path": str(ack_path.relative_to(self.evidence)),
                                    **identity(ack_raw),
                                    "inline_custody": "ARTIFACT_ONLY_NOT_REMOTELY_RECOVERED"}
                self.report["inline_ack_cap_bytes"] = 1024 * 1024
                self.report.setdefault("inline_ack_encoded_bytes", 0)
                if len(ack_raw) <= 1024 * 1024:
                    ack_packed = gzip.compress(ack_raw, compresslevel=9, mtime=0)
                    ack_encoded = base64.b64encode(ack_packed).decode("ascii")
                    if self.report["inline_ack_encoded_bytes"] + len(ack_encoded) <= 1024 * 1024:
                        row["local_ack"].update({
                            "inline_custody": "COMPLETE_ENCODING",
                            "encoding": "base64-of-gzip", "encoded": ack_encoded,
                            "compressed_object": identity(ack_packed)})
                        self.report["inline_ack_encoded_bytes"] += len(ack_encoded)
                row["status"] = "THREE_GATES_PASS_PENDING_FINAL_INTEGRITY"
                for path in (target, ilean, audit_object, ack_path):
                    self.input_pins[str(path)] = fingerprint(path)
                    self.protected.append(path)
                self.save()
                module_result = {
                    "schema": "P196_ROOT949_FIXED_MODULE_RESULT_V1", "module": module,
                    "target": row, "stage_records": stages, "local_ack": ack,
                    "manifest": self.activation["manifest"], "runner": self.activation["runner"],
                    "external_admission": False}
                write_exact(self.evidence / "module_results" / (prefix + ".json"),
                            json_bytes(module_result))
                ready.add(module)
            except BaseException:
                row["status"] = "FAILED_OR_UNKNOWN"
                self.report["blocked_targets"] = [s["module"] for s in self.manifest["targets"][index + 1:]]
                self.save()
                raise
        self.report["status"] = "BATCH_THREE_GATES_PENDING_FINAL_INTEGRITY"

    def execute(self):
        self.bind_bootstrap_restoration_budget()
        self.authority()
        m = self.manifest
        source_root, objects = self.prepare_batch_inputs()
        standard_file = self.work / "STANDARD_LIBRARY_PINS.json"
        self.download(m["standard_url"], standard_file, m["standard"])
        write_exact(self.evidence / "STANDARD_LIBRARY_PINS.json", standard_file.read_bytes())
        toolchain, checker_root = self.work / "toolchain", self.work / "checker"
        toolchain.mkdir()
        checker_root.mkdir()
        archive = self.work / "lean-4.19.0-linux.tar.zst"
        self.download("https://github.com/leanprover/lean4/releases/download/v4.19.0/lean-4.19.0-linux.tar.zst",
                      archive, {"bytes":343842845,"sha256":"6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe"})
        env = self.environment(toolchain, objects)
        self.stage("setup01_unpack", ["/usr/bin/tar", "--zstd", "-xf", str(archive),
                   "--strip-components=1", "-C", str(toolchain)], self.work, env)
        lean = toolchain / "bin/lean"
        require(fingerprint(lean)["sha256"] == "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023",
                "Lean executable pin mismatch")


        checker_archive = self.work / "checker.tar.gz"
        self.download("https://codeload.github.com/leanprover/lean4checker/tar.gz/" + CHECKER_REF,
                      checker_archive, {"bytes":13846,"sha256":"232175865b9e207480425051373d50d68328aa21eeaf2c1b438f2bd686a1aa85"})
        with tarfile.open(checker_archive, "r:gz") as archive_in:
            for member in archive_in:
                parts = PurePosixPath(member.name).parts
                require(parts and parts[0] == "lean4checker-" + CHECKER_REF and
                        not PurePosixPath(member.name).is_absolute() and ".." not in parts,
                        "Invalid checker archive path")
                require(not member.issym() and not member.islnk() and
                        (member.isdir() or member.isfile()), "Unexpected checker member")
                if len(parts) == 1:
                    continue
                path = checker_root.joinpath(*parts[1:])
                if member.isdir():
                    path.mkdir(parents=True, exist_ok=True)
                else:
                    stream = archive_in.extractfile(member)
                    require(stream is not None, "Missing checker archive data")
                    with stream:
                        write_exact(path, stream.read(), member.mode & 0o777)
        require((checker_root / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.19.0",
                "Checker source uses different Lean")
        self.stage("setup02_checker_build", [str(toolchain / "bin/lake"), "build", "Lean4Checker", "lean4checker"],
                   checker_root, env, protected=self.protected)
        checker = checker_root / ".lake/build/bin/lean4checker"
        checker_identity = identity(checker.read_bytes())
        checker_mode = fingerprint(checker)["permissions"]
        self.report["checker_build_identity"] = {
            "source_commit": CHECKER_REF,
            "source_archive": identity(checker_archive.read_bytes()),
            "output": checker_identity, "permissions": checker_mode,
            "successful_build_stage": "setup02_checker_build",
            "historical_comparison_not_an_operative_pin": m["historical_checker_output"]}
        atomic_json(self.evidence / "CHECKER_BUILD_IDENTITY.json",
                    self.report["checker_build_identity"])
        self.save()
        policy = m["checker_build_policy"]
        require(policy["kind"] == "EXACT_OFFICIAL_SOURCE_BUILD_OBSERVED_OUTPUT",
                "Wrong checker build policy")
        require(policy["source_commit"] == CHECKER_REF and
                self.report["checker_build_identity"]["source_archive"]["sha256"] ==
                policy["source_archive_sha256"], "Checker source provenance mismatch")
        require(checker_identity["bytes"] > 0 and checker_mode == 0o755,
                "Checker object missing or wrong mode")
        checker_fixed = fingerprint(checker)
        require(checker_fixed["bytes"] == checker_identity["bytes"] and
                checker_fixed["sha256"] == checker_identity["sha256"] and
                checker_fixed["permissions"] == checker_mode,
                "Checker changed before fixed input binding")
        self.input_pins[str(checker)] = checker_fixed
        require(m["prior_controller_seconds"] + m["limits"]["whole_seconds"] <=
                m["cumulative_controller_cap_seconds"] + 1e-9,
                "Controller history would exceed cumulative budget")
        standards = unique_json(standard_file.read_bytes())["files"]
        require(len(standards) == 1471 and len({r["path"] for r in standards}) == 1471,
                "Wrong standard-library inventory")
        for row in standards:
            parts = PurePosixPath(row["path"])
            require(not parts.is_absolute() and ".." not in parts.parts, "Invalid standard path")
            path = toolchain / row["path"]
            got = fingerprint(path)
            require(got == {k: row[k] for k in ("bytes", "sha256", "permissions")}, "Changed standard library")
            self.runtime_records.append({"path": str(path), **got})
        for filename, size, sha in [
            ("libleanshared.so",153918616,"2ab605c74c78f9ba4431a7b5305a4b28a9071d8a826f223eb14fe5530f78e14d"),
            ("libleanshared_1.so",6120,"44bc5837306f8e24a5db0db56d56ca3114415bd65e3b107426d3c93e21d20098"),
            ("libInit_shared.so",6120,"44bc5837306f8e24a5db0db56d56ca3114415bd65e3b107426d3c93e21d20098")]:
            path = toolchain / "lib/lean" / filename
            got = fingerprint(path)
            require(got["bytes"] == size and got["sha256"] == sha, "Shared-library pin mismatch")
            self.runtime_records.append({"path": str(path), **got})
        self.runtime_records.extend({"path": str(p), **fingerprint(p)} for p in (lean, checker))
        require(self.runtime_records[-1]["bytes"] == checker_identity["bytes"] and
                self.runtime_records[-1]["sha256"] == checker_identity["sha256"],
                "Checker changed between build record and protected proof gate")
        self.protected.extend(Path(r["path"]) for r in self.runtime_records[-5:])
        self.report["runtime_input_count"] = len(self.runtime_records)
        self.report["official_checker_source_commit"] = CHECKER_REF
        self.report["checker_object"] = fingerprint(checker)
        atomic_json(self.evidence / "RUNTIME_BINDINGS.json", self.runtime_records)
        self.execute_batch_stages(lean, checker, source_root, objects, env)


    def minimal_failure(self, reason):
        """No product capture or integrity rehash after the absolute deadline."""
        cleanup_started = time.monotonic_ns()
        proc = self.current_process
        cleanup = {"pid": None, "members_after": None}
        if proc is not None:
            cleanup["pid"] = proc.pid
            try:
                os.killpg(proc.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            try:
                proc.wait(timeout=1)
            except subprocess.TimeoutExpired:
                cleanup["wait_timeout"] = True
            cleanup["members_after"] = proc_group_members(proc.pid)
        cleanup["seconds"] = (time.monotonic_ns() - cleanup_started) / 1e9
        previous = self.evidence / "RESULT.json"
        if previous.exists():
            os.replace(previous, self.evidence / "RESULT_BEFORE_FAILURE.json")
        stage_keys = ("name", "status", "started", "launch_state", "pid", "pgid",
                      "started_unix_ns", "ended_unix_ns", "elapsed_seconds",
                      "returncode", "limit_reason", "raw_log_paths", "cleanup_seconds",
                      "process_group_members_after", "cpu_seconds", "exception")
        minimal = {"schema": self.report["schema"], "status": reason,
          "native_acceptance": False, "module": MODULE, "github": self.report["github"],
          "task": self.report["task"], "source": self.manifest["source"],
          "audit": self.manifest["audit"], "limits": self.manifest["limits"],
          "elapsed_seconds": (time.monotonic_ns() - self.start_ns) / 1e9,
          "proof_invocations_started": self.report["proof_invocations_started"],
          "unknown_launches": self.report.get("unknown_launches", []),
          "provider_compile_replay": 0, "failure": self.report.get("failure"),
          "target_results": self.report.get("target_results", []),
          "blocked_targets": self.report.get("blocked_targets", []),
          "bootstrap_restoration": self.report.get("bootstrap_restoration"),
          "stages": [{k: row.get(k) for k in stage_keys} for row in self.report["stages"]],
          "heavy_finalization_skipped": True, "failure_cleanup": cleanup,
          "raw_evidence_directory": str(self.evidence),
          "previous_state": "RESULT_BEFORE_FAILURE.json"}
        self.report = minimal
        self.save()
        print("ROOT949_NATIVE3410_RESULT_BEGIN", flush=True)
        print(json.dumps(minimal, sort_keys=True), flush=True)
        print("ROOT949_NATIVE3410_RESULT_END", flush=True)

    def finalize(self):
        self.check_deadline()
        proc = getattr(self, "current_process", None)
        if proc is not None and proc.poll() is None:
            stop_group(proc.pid)
            proc.wait(timeout=3)
        errors = []
        for path, expected in self.input_pins.items():
            self.check_deadline()
            try:
                if fingerprint(Path(path)) != expected:
                    errors.append("source_or_provider:" + path)
            except WholeDeadline:
                raise
            except Exception as error:
                errors.append(str(error))
        if self.compiled_target is not None:
            try:
                if fingerprint(self.compiled_target) != self.compiled_pin:
                    errors.append("compiled_target_changed")
            except WholeDeadline:
                raise
            except Exception as error:
                errors.append(str(error))
        for row in self.runtime_records:
            self.check_deadline()
            try:
                got = fingerprint(Path(row["path"]))
                if got != {k: row[k] for k in ("bytes", "sha256", "permissions")}:
                    errors.append("runtime:" + row["path"])
            except WholeDeadline:
                raise
            except Exception as error:
                errors.append("runtime_read:" + str(error))
        for spec in self.manifest["targets"]:
            for kind in ("source", "audit"):
                path = self.evidence / "inputs" / Path(*spec["module"].split(".")) / (kind + ".lean")
                if path.exists():
                    try:
                        check(path.read_bytes(), spec[kind], spec["module"] + ":" + kind)
                    except WholeDeadline:
                        raise
                    except Exception as error:
                        errors.append(str(error))
                else:
                    errors.append("missing_exact_input_evidence:" + str(path))
        self.report["final_integrity_errors"] = errors
        self.report["runtime_inputs_unchanged"] = bool(self.runtime_records) and not errors
        self.report["source_audit_unchanged"] = not errors
        paths = []
        for spec in self.manifest["targets"]:
            relative = Path(*spec["module"].split("."))
            audit_relative = Path(*spec["audit_module"].split("."))
            paths.extend((self.work / "objects" / relative.with_suffix(".olean"),
                          self.work / "objects" / relative.with_suffix(".ilean"),
                          self.work / "objects" / audit_relative.with_suffix(".olean")))
        products = []
        inline_product_bytes = 0
        inline_product_cap = 4 * CHUNK
        for index, path in enumerate(paths):
            self.check_deadline()
            if path.exists():
                raw = path.read_bytes()
                product = {"relative_path": str(path.relative_to(self.work / "objects")),
                           **identity(raw), "permissions": path.stat().st_mode & 0o777}
                write_exact(self.evidence / "objects" / product["relative_path"], raw)
                if len(raw) <= 16 * CHUNK:
                    encoded = base64.b64encode(gzip.compress(raw, mtime=0)).decode("ascii")
                    carrier_name = "product_carriers/" + product["relative_path"] + ".gzip.b64"
                    carrier_raw = (encoded + "\n").encode()
                    write_exact(self.evidence / carrier_name, carrier_raw)
                    product.update({"encoding": "base64-gzip", "carrier": carrier_name,
                                    "carrier_identity": identity(carrier_raw),
                                    "compressed_identity": identity(base64.b64decode(encoded, validate=True)),
                                    "carrier_parts": 1, "artifact_carrier_complete": True,
                                    "remote_recovery": "NOT_OBSERVED_BY_RUNNER"})
                    if inline_product_bytes + len(encoded) <= inline_product_cap:
                        product["encoded"] = encoded
                        product["inline_status"] = "COMPLETE_ENCODING"
                        inline_product_bytes += len(encoded)
                    else:
                        product["inline_status"] = "CARRIER_ONLY_NOT_REMOTELY_RECOVERED"
                else:
                    product["encoding"] = "ARTIFACT_ONLY"
                    product["inline_status"] = "RAW_ARTIFACT_ONLY_NOT_REMOTELY_RECOVERED"
                    product["remote_recovery"] = "NOT_OBSERVED_BY_RUNNER"
                products.append(product)
        self.check_deadline()
        self.report["generated_products"] = products
        self.report["product_count"] = len(products)
        self.report["inline_product_bytes"] = inline_product_bytes
        self.report["inline_product_cap_bytes"] = inline_product_cap
        self.report["lossless_carrier_count"] = sum("carrier" in item for item in products)
        self.report["custody_qualification"] = "Full artifact remains authoritative; carrier-only entries are not remotely recovered by this runner."
        self.report["external_admission"] = False
        proof = [row for row in self.report["stages"] if row["proof"]]
        targets = self.report.get("target_results", [])
        passed = (self.report["status"] == "BATCH_THREE_GATES_PENDING_FINAL_INTEGRITY" and
                  len(proof) == 24 and all(row["status"] == "PASS" for row in proof) and
                  len(targets) == 8 and all(
                      row["status"] == "THREE_GATES_PASS_PENDING_FINAL_INTEGRITY" and row["local_ack"]
                      for row in targets) and
                  len(self.runtime_records) == 1476 and not errors and self.remaining() > 0)
        self.report["native_acceptance"] = passed
        self.report["status"] = "PASS_EIGHT_MODULES_THREE_GATES_FINAL_INTEGRITY" if passed else "FAILED_OR_INCOMPLETE"
        self.save()
        print("ROOT949_NATIVE3410_RESULT_BEGIN", flush=True)
        print(json.dumps(self.report, sort_keys=True), flush=True)
        print("ROOT949_NATIVE3410_RESULT_END", flush=True)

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


def main():
    require(len(sys.argv) == 4, "Expected manifest, activation and fresh output root")
    manifest_path, activation_path, root = map(Path, sys.argv[1:])
    manifest_raw, activation_raw = manifest_path.read_bytes(), activation_path.read_bytes()
    manifest, activation = unique_json(manifest_raw), unique_json(activation_raw)
    check(Path(__file__).read_bytes(), activation["runner"], "Runner activation binding")
    check(manifest_raw, activation["manifest"], "Manifest activation binding")
    require(manifest["status"] == "PREPARED_REQUIRES_SEPARATE_ACTIVATION", "Wrong manifest status")
    require(activation["source"] == manifest["source"] and activation["audit"] == manifest["audit"],
            "Activation source/audit mismatch")
    validate_fixed_batch(manifest, activation)
    run = Run(root.resolve(), manifest, activation, identity(activation_raw))
    def deadline(_signum, _frame):
        run.deadline_fired = True
        raise WholeDeadline("Absolute whole controller deadline")
    signal.signal(signal.SIGALRM, deadline)
    try:
        run.check_deadline()
        signal.setitimer(signal.ITIMER_REAL, run.remaining())
        write_exact(run.evidence / "MANIFEST.json", manifest_raw)
        write_exact(run.evidence / "ACTIVATION.json", activation_raw)
        write_exact(run.evidence / "RUNNER.py", Path(__file__).read_bytes())
        try:
            run.execute()
        except WholeDeadline:
            raise
        except BaseException as error:
            run.report["failure_type"] = type(error).__name__
            run.report["failure"] = str(error)
            run.report["traceback"] = traceback.format_exc()
            run.report["status"] = "FAILED_DURING_EXECUTION"
            run.save()
        run.check_deadline()
        run.finalize()
    except WholeDeadline as error:
        run.report["failure"] = str(error)
        run.minimal_failure("ABSOLUTE_WHOLE_DEADLINE_REACHED")
    except BaseException as error:
        run.report["failure"] = type(error).__name__ + ":" + str(error)
        run.minimal_failure("FINALIZATION_FAILED")
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
    return 0 if run.report["native_acceptance"] else 1

if __name__ == "__main__":
    sys.exit(main())
