#!/usr/bin/env python3
"""Static-fixture process guard for the unchanged repository maintenance suite.

Call install in the same fresh Python worker that runs unfiltered unittest
discovery, then call finalize in a finally block. No test result is synthesized.
The guard does not rewrite subprocess arguments, environments, streams or exits.

This is a Python audit-event boundary, not an operating-system sandbox. Child
interpreters, shell commands, Git internals and compiler descendants do not
inherit this hook. Allowed child programs therefore have exact, closed fixture
bodies and validated delegation targets. Their descendants are statically bound,
not dynamically intercepted. The runner must report that distinction.
"""
from __future__ import annotations

import ast
import configparser
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import sys
import tempfile
import threading
import time

BOUND_FILES = json.loads("{\"tools/test_archive_attempt_processes.py\":{\"sha256\":\"c9fbc7748ea86c57e663e4291b24ff2838c6106c190a6da09033ca74c668f3f7\",\"bytes\":18774,\"git_blob\":\"c154c6c566e54a97d4733aaee62fbe3f78a8a0bb\"},\"tools/test_archive_continuation.py\":{\"sha256\":\"17237d08843e2e5ec6ddfb29cfad6fae3a51b4699622a2797d805f55ad923777\",\"bytes\":14973,\"git_blob\":\"a8b5c205f34796cfee1877740b46ccce5ca6d988\"},\"tools/test_archive_continuation_plan.py\":{\"sha256\":\"aba90877cbf5cf9560e1d580d6b5473995cd0d23ba7cc7a70b1e9ca007e525d1\",\"bytes\":9527,\"git_blob\":\"9ff79b8d00e828bcb97a660ff795283525ae1429\"},\"tools/test_archive_input_gate.py\":{\"sha256\":\"3117752682b0bca10d2cc2951fa7fbc985e66691f5b69ebaefd9a58ff7d36ace\",\"bytes\":3766,\"git_blob\":\"5e943af3ea2106ca7b5da776df0f83db97306df0\"},\"tools/test_archive_k7c003_diagnostic.py\":{\"sha256\":\"d76645daa974245fec3efa10c80e509b6f67df86bb4fce45ab3bca8fc6e19022\",\"bytes\":12470,\"git_blob\":\"aeb1d1acf6d083d7509f75ccfd69bcb3fbdb1c8f\"},\"tools/test_archive_progress.py\":{\"sha256\":\"5f5bfa1d32ef23894c91f9bfef7398d79152bcaf742c1ad16d3db308aad4d189\",\"bytes\":8623,\"git_blob\":\"a367b60ca3b68784a0001cf9118b660f793c64fb\"},\"tools/test_archive_serial_action.py\":{\"sha256\":\"f1cfab3c2ba8a259ad1c03ca7663d141719f9f9875b8c5ac0c5318f5c85a0028\",\"bytes\":6490,\"git_blob\":\"75d8bd06a0b7f88c803caca94263e747d6073435\"},\"tools/test_archive_serial_continuation.py\":{\"sha256\":\"cba99debe31e17b7acb6e39b3cfb187f2806c4d90f915fc77439d0d8bcb462df\",\"bytes\":5368,\"git_blob\":\"9ac2a508cfc599bc242cc22365ffc5131c579827\"},\"tools/test_archive_serial_profile.py\":{\"sha256\":\"8c12ee706e088b2edb521517d1970a77c36e6e04576594b493e667efce6689ae\",\"bytes\":5534,\"git_blob\":\"a23791004877175c5ae6a23a343b211d8729c9ed\"},\"tools/test_audit_checkpoints.py\":{\"sha256\":\"fd6d538cf5c4f5103db9e760114af82fc63d9c2266b1799fa91084a76fa96dd3\",\"bytes\":109038,\"git_blob\":\"064b949fdf3ebaa5d269a7c4ec64023f352cc490\"},\"tools/test_catalog_documentation_language.py\":{\"sha256\":\"624f14e8ab05b821828fb10c235b46c7e96522be256d58ab8066a2d7686e00c3\",\"bytes\":11055,\"git_blob\":\"0ea274845d60cac1304bb9a17c92cd97d8361a30\"},\"tools/test_check_composed_evidence.py\":{\"sha256\":\"5e9132e7814d6746df456180a7edf7ea4a198cae09601626ca98e22936a8d1c1\",\"bytes\":65984,\"git_blob\":\"455c615a1b8d8f86acb9d4ac06dc29b4b8cc97ac\"},\"tools/test_check_documentation_language.py\":{\"sha256\":\"5d697c4ce79423a7028a69b7dfc418c866b12fd810be31d58708b33cd737a6cd\",\"bytes\":14735,\"git_blob\":\"daf3a85f5de45a632abd21e8b31c16c89f50d3c6\"},\"tools/test_check_references.py\":{\"sha256\":\"a24a812f25643d05d2e69d4bf98a0b9159f0d4707fe6614005d0b25c87af2dcc\",\"bytes\":17363,\"git_blob\":\"dc7a7f0533df03de007fbb6a668fe0fd3dfcee6b\"},\"tools/test_documentation_embedded_evidence.py\":{\"sha256\":\"45e3cda434ac865c7e27d5d14bab9865da346bf596881369ce777047f3abc02a\",\"bytes\":8480,\"git_blob\":\"368eea4d6175a71b1ecff94ae78f95bae21440a1\"},\"tools/test_documentation_translation_provenance.py\":{\"sha256\":\"224d1e4b5f0efe22bb60d2e3958ee3aaf67a10dfcf9073076a256d313567faba\",\"bytes\":22391,\"git_blob\":\"29218ca1d15c5021b4fe9fc5274998e0ae15fdb9\"},\"tools/test_finalize_history.py\":{\"sha256\":\"03f1fc20095ae21fa62d11d574d4ee43352717fd482c4209ed8cb25fb67f333f\",\"bytes\":7389,\"git_blob\":\"24ed3c0a86a654a1b1402e70e03d7af264e66820\"},\"tools/test_historical_preservation_ledger.py\":{\"sha256\":\"08be73eb57d6343b4e1478dc2c0123917e3da4988f5b4fe9bd6246004c0e523b\",\"bytes\":18753,\"git_blob\":\"4a90b5b74354aa392a4764e2ecf66eab397dacf6\"},\"tools/test_lean_source.py\":{\"sha256\":\"8e3981ffd9e781320596a39daf8b4ac2b4fcfcb1f17816735f79e5efb13893dd\",\"bytes\":2773,\"git_blob\":\"f181b18f49ebe80c88bbffdc35e24d50e67bf040\"},\"tools/test_prepare_archive_audit.py\":{\"sha256\":\"f63d8ad363907fcfa65863102d50ffb6f02b2bdde99e7ebe7d8dbe67dfa7d510\",\"bytes\":2761,\"git_blob\":\"099166f8ddd0f07cfc2949b0f1cacc167d78dc6e\"},\"tools/test_reconcile_consolidated_branches.py\":{\"git_blob\":\"76daeb535eb03126746277e2ff314ff363432829\",\"sha256\":\"3d4679cbfd141655b07db38485840846fffbd218b74c4d8c4f2fce36df79f795\",\"bytes\":31277},\"tools/test_reference_receipts.py\":{\"sha256\":\"1da0032607e13f4f1b2c0be456e0cc53791fb13840ed7aa947c53b7ad7245fe3\",\"bytes\":4502,\"git_blob\":\"f151b6331d50e2e3a0649eaa1b797f36a25e25d0\"},\"tools/test_research_catalog.py\":{\"sha256\":\"d7cc18e2e91b59ec1b6a7ba2af882e2abcf739bb93c01cd7263608d97b98bcea\",\"bytes\":34299,\"git_blob\":\"c6e611762901a4c53453f6ccf66a16a746305c14\"},\"tools/test_retire_consolidated_branches.py\":{\"sha256\":\"ba8ac72afad8781fbfc2a1416ca8490c1c45a1d9fd7f19804effa1a1b1d04952\",\"bytes\":19552,\"git_blob\":\"82edab43a5b26c1fa1ad566a411f446a68ef064a\"},\"tools/test_serotine11_v2_archive.py\":{\"sha256\":\"73cae13f5d5189822553970e94594f274e4b58a4232723b7c9e015f89249df4e\",\"bytes\":12503,\"git_blob\":\"5fb267b48e074a1916d7e0043ac6ef139eb9adf4\"},\"tools/test_serotine13_archive_validator.py\":{\"sha256\":\"2bef2f9e20fe46a6d00bb8f303864c680ee9f1e746e937a9ee39085889040fe5\",\"bytes\":17148,\"git_blob\":\"b299fd11df9d04ab10200b08f307e7f61ef7b40e\"},\"tools/test_serotine5_uncompiled_archive.py\":{\"sha256\":\"1849668af9d28fc8c4851e75510bb88e0fd32ed6f79fbe2d80a1c44d84fdeece\",\"bytes\":11694,\"git_blob\":\"89325657ddfcb9803846b2c400e151fc980f67d2\"},\"tools/test_serotine_archive_manifests.py\":{\"sha256\":\"24c434ce98762c56fc87e58699f67b0dc25f4fca5fcdc644cfeaea61eb0b502d\",\"bytes\":11416,\"git_blob\":\"e1d8bf3f382285e09777e19822099aafe0d1c701\"},\"tools/test_serotine_extra_archive_manifests.py\":{\"sha256\":\"1a84bc788bb523ae720790991bdf88240fe9f0021446cff3baf826623e5990ab\",\"bytes\":12323,\"git_blob\":\"3281d8f32f99f5179d5f9d172f15b60421161890\"},\"tools/test_source_coverage.py\":{\"sha256\":\"5aa1e3da073c88c2b3e51f26e26b01240b60a10eba4549878a031b19bd6fd9fe\",\"bytes\":19847,\"git_blob\":\"00c492a2305d323351b42c8a7822df51ef52eee1\"},\"tools/test_verify_archive.py\":{\"sha256\":\"02d4e8faf1ade88b75e787dfe8d920e8cbe6df15a7bb4c6ce44d4cd50713264a\",\"bytes\":22280,\"git_blob\":\"6b8b41f2b1f62d3a0b5ccedd92b3c79905fcf226\"},\"tools/test_verify_options.py\":{\"sha256\":\"f4fee8e34389d7365888d4447ead9c0da18d2644187393dc4c12b73eef9ddc88\",\"bytes\":4029,\"git_blob\":\"75a8b6baa8921c7ea841f6967fb6e0cf6e0307dc\"},\"tools/test_verify_selection.py\":{\"sha256\":\"f0bcc10dd038d801fb7789134b9e5f2d756ffca2858395bc1581b9b9d8ee7718\",\"bytes\":9585,\"git_blob\":\"bcf4ea204c7858e1529cc3a4a59a1b74f90ed7a0\"},\"tools/archive_attempt_processes.py\":{\"sha256\":\"e171e915b0f8ea35cc0d1bf9d938c1e08b5c2908d3e55e3d58f13a7a64b6f360\",\"bytes\":16616,\"git_blob\":\"c70717e5fc5fc71f1b55c98ed9089e8de5dad967\"},\"tools/archive_continuation.py\":{\"sha256\":\"33ca93f3be6eff4ce4aa8a46818626e57d94d217d5cb454c85c448b50aa0036a\",\"bytes\":45160,\"git_blob\":\"46b625e035dd309e4eafd2b56ba857ccf794e2ba\"},\"tools/archive_continuation_plan.py\":{\"sha256\":\"f8dabfc71e3db2f12360fcc4369a315e2929bc43aee9b7c9421bf0d3117d2d25\",\"bytes\":10562,\"git_blob\":\"fd59aa1e10ae1d53d98c0766b8c44ee4b06d0c4f\"},\"tools/archive_input_gate.py\":{\"sha256\":\"9b4acecc8ccf80e5cfa2a52a64e14d4511505019408cf33cf2ed64961c50c202\",\"bytes\":4968,\"git_blob\":\"d0def0433194d98a2b66ca909b3e4dc055b6aed4\"},\"tools/archive_k7c003_diagnostic.py\":{\"sha256\":\"f1db8f3de77e9da6dc32ba5f3e4313a1e8992d0c282c8d20f27339472ab28343\",\"bytes\":30117,\"git_blob\":\"13fc114f0eaa1ab467e6b61996bed42e5284900c\"},\"tools/archive_progress.py\":{\"sha256\":\"117f595e8926ff19f097f2cf5a9f1c6d84e6b1507222d53f11e83d1c46d002dc\",\"bytes\":18030,\"git_blob\":\"bb150aca41f1d3fffcb5428f03491a91e42d37bb\"},\"tools/archive_serial_continuation.py\":{\"sha256\":\"23d1b8923e1592ab2f882b892257c52c8d556b68723688f45a47bbc193abff53\",\"bytes\":8485,\"git_blob\":\"8d71d096c2e928f0ce49c6d779b30ac82286b74c\"},\"tools/archive_serial_profile.py\":{\"sha256\":\"6af4304edc5dd6d23f64c53b37ca8c36ac4afadd47f9e0c8cb12dca77b474b53\",\"bytes\":5743,\"git_blob\":\"f9ac08073515118d46c9a326f05ec9cb8df13f0a\"},\"tools/audit_checkpoints.py\":{\"sha256\":\"6565b3d3ff9616d16314128b7a89b6568dde6be6cbef9e2fbb94e28b53309859\",\"bytes\":218732,\"git_blob\":\"bea83026fbe4b9b1cf39dbc0c969913236825436\"},\"tools/check_composed_evidence.py\":{\"sha256\":\"e0f772d7d7ece8a73b8db756004f6856d0aa0724104aeaf13c937ddc1cd00dea\",\"bytes\":178293,\"git_blob\":\"6721bb70970a3eebf0bf39855e12a4f2e7be3b80\"},\"tools/check_documentation_language.py\":{\"sha256\":\"5666a15ffbe36dd6e2b3e762eb3ffb1e1240be5ee4b4789f0dc15462238323b9\",\"bytes\":25649,\"git_blob\":\"266db6627979fdf05ccac445865e617753b87cfa\"},\"tools/check_references.py\":{\"sha256\":\"db33e519f5f519ef681ed8743c32716ca03a9c76128bbd7e62c9197e611a6c3e\",\"bytes\":14312,\"git_blob\":\"d4a341d6c57057fe3f8eb6cef1068bfc26e58227\"},\"tools/prepare_archive_audit.py\":{\"sha256\":\"667e2d2106e82aba72967c2e78830accc4fecdc1043969808e98eecb23cd56b6\",\"bytes\":1874,\"git_blob\":\"78645a5c1c7cbd5b18b3cdd83015eb93e86ff4c5\"},\"tools/reference_audit_support.py\":{\"sha256\":\"c1412f1bf3f090395b0e063c24f0ff152db88d33c02fc2d03d57b6f7d6340934\",\"bytes\":28060,\"git_blob\":\"a9e77e99f1fde768e47b8ca18da3578c873b2ef0\"},\"tools/research_catalog.py\":{\"sha256\":\"cfcae7c040ab58e8d6b8238e4dbe9d69ce75fce53b49fa59a292dcfb679b11d8\",\"bytes\":96483,\"git_blob\":\"ca216b91f58b2c4a30a4609466ffee38591aecf0\"},\"tools/source_coverage.py\":{\"sha256\":\"a8c107da6fdba103b69762f8dffb9f6cd22fbc84cd609486976db4f22b738a0b\",\"bytes\":19513,\"git_blob\":\"1968e4eb9273ae86fdb0e907aea47d3d2a001c89\"},\"tools/verify.py\":{\"sha256\":\"825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9\",\"bytes\":26746,\"git_blob\":\"10fbd2b28ebef21370adac7f9a18f0a91632b5d3\"},\"tools/verify_archive.py\":{\"sha256\":\"194a375611e84d2c74c396a2475b3efab50c917fb889288e530cb9501e7faaa3\",\"bytes\":34750,\"git_blob\":\"7ed01d3a0aa2f40388073be2a485d6456120bbae\"},\"tools/reconcile_consolidated_branches.py\":{\"git_blob\":\"2f4b313be1646992cdf36c945b82dd9fdf83cc8e\",\"sha256\":\"0d48707cf232e1a8462fa4a6d828835f7417928fe463a018a5905e5a15e7ac20\",\"bytes\":18746},\"tools/retire_consolidated_branches.py\":{\"git_blob\":\"7f6fd3c3486a5ac32d9d383410bbabc5fa0005b8\",\"sha256\":\"38712841facbf543afbdfd6a391d2ddb337960122cb17c9e026340a6545b2f3b\",\"bytes\":17602,\"commit\":\"2af41eb13d6486d25a6283e04047cd89d8ead3a4\"},\"tools/lean_source.py\":{\"git_blob\":\"e5be91155c1263d12742047dee17bfc1a831b411\",\"sha256\":\"95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764\",\"bytes\":2359},\".github/actions/verify-archive/action.yml\":{\"sha256\":\"c19817853d6c0c4748ce5962dee9bb33a05a60c6dc2863e86711e791fcf2c81a\",\"bytes\":6838,\"url\":\"https://github.com/taco-jpg/p196-algorithm/blob/2af41eb13d6486d25a6283e04047cd89d8ead3a4/.github/actions/verify-archive/action.yml\"}}")
_STATE = None


class FullSuiteGuardError(RuntimeError):
    """An unbound process or network operation was rejected before launch."""


def _digest(raw):
    return hashlib.sha256(raw).hexdigest()


def _inside(path, parent):
    try:
        path.relative_to(parent)
        return True
    except ValueError:
        return False


def _assignment(tree, name):
    found = [n.value for n in tree.body if isinstance(n, ast.Assign)
             and any(isinstance(t, ast.Name) and t.id == name for t in n.targets)]
    if len(found) != 1:
        raise FullSuiteGuardError("Expected one pinned literal: " + name)
    value = ast.literal_eval(found[0])
    if not isinstance(value, str):
        raise FullSuiteGuardError("Expected string literal: " + name)
    return value


def _written_literal(tree, marker):
    values = []
    for node in ast.walk(tree):
        if (isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute)
                and node.func.attr == "write_text" and node.args):
            try:
                value = ast.literal_eval(node.args[0])
            except (ValueError, TypeError, SyntaxError):
                continue
            if isinstance(value, str) and marker in value:
                values.append(value)
    if len(values) != 1:
        raise FullSuiteGuardError("Ambiguous pinned written fixture: " + marker)
    return values[0]


class _Guard:
    def __init__(self, repository_root, evidence_root):
        self.repo = Path(repository_root).resolve(strict=True)
        self.evidence = Path(evidence_root).resolve(strict=True)
        if not self.repo.is_dir() or not self.evidence.is_dir():
            raise FullSuiteGuardError("Repository and evidence must be existing directories")
        global_config = os.environ.get("GIT_CONFIG_GLOBAL", "")
        if os.environ.get("GIT_CONFIG_NOSYSTEM") != "1" or not global_config:
            raise FullSuiteGuardError("Runner must isolate system/global Git configuration")
        self.global_config = Path(global_config).resolve(strict=True)
        if (not _inside(self.global_config, self.evidence)
                or self.global_config.read_bytes() != b""):
            raise FullSuiteGuardError("GIT_CONFIG_GLOBAL must be an empty owned evidence file")
        self.raw = {}
        self.pins = {}
        for rel, pin in BOUND_FILES.items():
            path = self.repo / rel
            raw = path.read_bytes()
            if len(raw) != pin["bytes"] or _digest(raw) != pin["sha256"]:
                raise FullSuiteGuardError("Pinned suite source differs: " + rel)
            if path.is_symlink():
                raise FullSuiteGuardError("Pinned source is a symlink: " + rel)
            self.raw[rel] = raw
            self.pins[str(path.resolve())] = pin
        expected_tests = sorted(p for p in BOUND_FILES if p.startswith("tools/test_"))
        observed_tests = sorted("tools/" + p.name for p in (self.repo / "tools").glob("test_*.py"))
        if observed_tests != expected_tests or len(expected_tests) != 33:
            raise FullSuiteGuardError("The exact unfiltered 33-file test set differs")
        self.fixture_parent = self.evidence / "full-suite-fixtures"
        self.fixture_parent.mkdir(mode=0o700, exist_ok=False)
        self.previous_tempdir = tempfile.tempdir
        tempfile.tempdir = str(self.fixture_parent)
        self.roots = {}
        self.cc_outputs = {}
        self.binaries = {}
        self.allowed = []
        self.blocked = []
        self.network = []
        self.local = threading.local()
        self.active = True
        self.started = time.time()
        self.initial_env = dict(os.environ)
        self._derive_literals()
        self.system = {}
        for name in ("git", "jq", "cc", "bash", "python3"):
            path = shutil.which(name)
            if not path:
                raise FullSuiteGuardError("Required fixture tool missing: " + name)
            real = Path(path).resolve(strict=True)
            if _inside(real, self.repo) or _inside(real, self.evidence):
                raise FullSuiteGuardError("System fixture tool resolves inside work data: " + name)
            self.system[name] = {"path": str(real), "sha256": _digest(real.read_bytes())}
        python = Path(sys.executable).resolve(strict=True)
        self.system["python"] = {"path": str(python), "sha256": _digest(python.read_bytes())}
        self.data = {
            "schema": 1, "scope": "unfiltered repository maintenance suite",
            "bound_files": BOUND_FILES, "test_file_count": 33,
            "repository_root": str(self.repo), "evidence_root": str(self.evidence),
            "fixture_parent": str(self.fixture_parent),
            "system_tool_identities": self.system,
            "empty_global_git_config": str(self.global_config),
            "allowed_operations": self.allowed, "blocked_operations": self.blocked,
            "network_operations": self.network,
            "source_only_component": False,
            "python_audit_boundary": True, "operating_system_sandbox": False,
            "dynamic_descendant_interception": False,
            "descendant_contract": (
                "Exact pinned fixture code and delegation inputs are checked before "
                "parent launches. Git/compiler/shell/child-Python descendants are "
                "statically bound, not dynamically intercepted by this hook."),
            "test_results_are_external": True,
        }

    def _derive_literals(self):
        def tree(name):
            return ast.parse(self.raw["tools/" + name].decode("utf-8"))
        process = tree("test_archive_attempt_processes.py")
        self.supervisor = _assignment(process, "SUPERVISOR")
        self.writer = _assignment(process, "WRITER")
        self.parent = _assignment(process, "PARENT")
        process_bodies = [n.value for n in ast.walk(process)
                          if isinstance(n, ast.Constant) and isinstance(n.value, str)
                          and n.value.startswith("import os,sys;os.write(1,")]
        if len(process_bodies) != 1:
            raise FullSuiteGuardError("Synthetic process-body fixture is ambiguous")
        self.process_body = process_bodies[0]
        self.c_source = _assignment(tree("test_archive_k7c003_diagnostic.py"), "C_PROGRAM").encode()
        self.serial_leaf = _written_literal(tree("test_archive_serial_profile.py"), "ORIGINAL_ERROR")
        self.action_leaf = _written_literal(tree("test_archive_serial_action.py"), "FIXTURE_LAKE_LOG")
        self.action_verifier = _written_literal(tree("test_archive_serial_action.py"), "FIXTURE_EXIT")
        selection = tree("test_verify_selection.py")
        matches = []
        for node in ast.walk(selection):
            if (isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute)
                    and node.func.attr == "write" and len(node.args) == 2):
                try:
                    name, value = map(ast.literal_eval, node.args)
                except (ValueError, TypeError, SyntaxError):
                    continue
                if name == "bin/lake":
                    matches.append(value)
        if len(matches) != 1:
            raise FullSuiteGuardError("Recording Lake fixture is ambiguous")
        self.selection_leaf = matches[0]
        action = self.raw[".github/actions/verify-archive/action.yml"].decode().splitlines()
        start = action.index("      id: verify")
        stop = next(i for i in range(start + 1, len(action)) if action[i].startswith("    - name:"))
        run = next(i for i in range(start, stop) if action[i] == "      run: |")
        body = action[run + 1:stop]
        if any(line and not line.startswith("        ") for line in body):
            raise FullSuiteGuardError("Composite verification block indentation changed")
        self.action_shell = "\n".join(line[8:] if line else "" for line in body) + "\n"
        serial = self.raw["tools/archive_serial_profile.py"].decode()
        start = serial.index("+ r'''") + len("+ r'''")
        stop = serial.index("'''", start)
        self.serial_suffix = serial[start:stop]
        self.jq_query = ('if type != "array" then error("Expected a pull request array") '
                         'else .[] | [.number, .state, .base.ref, .base.repo.full_name, '
                         '.head.repo.full_name] | @json end')
        if self.jq_query not in "".join(
                n.value for n in ast.walk(tree("reconcile_consolidated_branches.py"))
                if isinstance(n, ast.Constant) and isinstance(n.value, str)):
            raise FullSuiteGuardError("Pinned PR query is absent")
        self.canary = "from lean_source import CANARY\nassert CANARY\n"
        self.report_fixtures = {
            "import pathlib, shutil, sys\n"
            'shutil.copyfile("fixture-report.json", sys.argv[2])\n'
            + "print(" + repr(marker) + ")\n"
            for marker in ("", "ALL CHECKS PASSED extra", "ALL CHECKS PASSED")
        }
        self.sleep_verifier = "import time\ntime.sleep(30)\n"

    def _origin(self):
        frame = sys._getframe(2)
        while frame is not None:
            name = frame.f_code.co_filename
            try:
                resolved = str(Path(name).resolve())
            except (OSError, ValueError):
                resolved = ""
            if resolved in self.pins:
                return {"path": str(Path(resolved).relative_to(self.repo)),
                        "line": frame.f_lineno, "function": frame.f_code.co_name}
            frame = frame.f_back
        raise FullSuiteGuardError("Process call has no pinned suite/source caller")

    def _owner(self, path):
        path = Path(path).resolve()
        candidates = [Path(p) for p in self.roots if _inside(path, Path(p))]
        if not candidates:
            raise FullSuiteGuardError("Path is outside newly observed fixture roots: " + str(path))
        root = max(candidates, key=lambda p: len(p.parts))
        if root.exists():
            st = root.stat()
            identity = [st.st_dev, st.st_ino]
            old = self.roots[str(root)]
            if old is None:
                self.roots[str(root)] = identity
            elif old != identity:
                raise FullSuiteGuardError("Fixture root identity changed")
        return root

    def _path(self, value, cwd):
        p = Path(os.fsdecode(value))
        return (p if p.is_absolute() else cwd / p).resolve()

    def _environment(self, env):
        value = dict(os.environ if env is None else env)
        value = {os.fsdecode(k): os.fsdecode(v) for k, v in value.items()}
        for name in ("LD_PRELOAD", "LD_AUDIT", "PYTHONSTARTUP", "PYTHONINSPECT",
                     "BASH_ENV", "ENV", "GIT_SSH", "GIT_SSH_COMMAND", "GIT_PROXY_COMMAND"):
            if value.get(name):
                raise FullSuiteGuardError("Unexpected executable environment override: " + name)
        return value

    def _resolve(self, executable, env, cwd):
        executable = os.fsdecode(executable)
        if "/" in executable:
            return self._path(executable, cwd)
        path = shutil.which(executable, path=env.get("PATH", os.defpath))
        if not path:
            raise FullSuiteGuardError("Unresolved executable: " + executable)
        return Path(path).resolve(strict=True)

    def _system(self, path, kind):
        expected = self.system[kind]
        if str(path) != expected["path"] or _digest(path.read_bytes()) != expected["sha256"]:
            raise FullSuiteGuardError("Unexpected system executable identity: " + kind)

    def _same_owner(self, paths):
        owners = [self._owner(path) for path in paths]
        if len(set(map(str, owners))) != 1:
            raise FullSuiteGuardError("Fixture delegation crosses temporary owners")
        return owners[0]

    def _cc(self, args, cwd):
        if len(args) != 5 or args[1] != "-O0" or args[3] != "-o":
            raise FullSuiteGuardError("Only the exact observer C fixture may be compiled")
        source, output = self._path(args[2], cwd), self._path(args[4], cwd)
        root = self._same_owner([source, output])
        if (source.name != "fake.c" or output.name != "lake"
                or source.parent != output.parent or source.parent.name != "real-lake"
                or not root.name.startswith("p196-observer-test-")
                or source.read_bytes() != self.c_source):
            raise FullSuiteGuardError("C fixture path or exact program differs")
        self.cc_outputs[str(output)] = {
            "source": str(source), "source_sha256": _digest(self.c_source),
            "compiler": self.system["cc"], "argv": list(args),
        }
        return "fixed-observer-C-fixture-compilation"

    def _lake(self, path, args, env, cwd, seen=None):
        seen = set() if seen is None else set(seen)
        if str(path) in seen:
            raise FullSuiteGuardError("Recursive fixture Lake delegation")
        seen.add(str(path))
        root = self._owner(path)
        raw = path.read_bytes()
        if str(path) in self.cc_outputs:
            plan = self.cc_outputs[str(path)]
            if (Path(plan["source"]).read_bytes() != self.c_source
                    or not raw.startswith(b"\x7fELF")):
                raise FullSuiteGuardError("Compiled C fixture identity is invalid")
            digest = _digest(raw)
            old = self.binaries.setdefault(str(path), digest)
            if digest != old:
                raise FullSuiteGuardError("Compiled synthetic fixture changed")
            permitted = (args == ["build", "a path with spaces", "--literal=$()"]
                         or args == ["build"]
                         or (len(args) == 2 and args[0] == "env"
                             and args[1] in {str(n) for n in range(16)}))
            if not permitted or env.get("TEST_CODE") not in {"0", "7", "11"}:
                raise FullSuiteGuardError("Unexpected observer C fixture invocation")
            if env.get("TEST_SIGNAL") not in (None, "15"):
                raise FullSuiteGuardError("Unexpected synthetic signal")
            return "compiled-fixed-observer-fixture"
        leaves = {
            self.serial_leaf.encode(): "serial-profile-recording-fixture",
            self.action_leaf.encode(): "composite-action-recording-fixture",
            self.selection_leaf.encode(): "selection-failing-recording-fixture",
        }
        if raw in leaves:
            kind = leaves[raw]
            if kind == "selection-failing-recording-fixture":
                if path != root / "bin/lake":
                    raise FullSuiteGuardError("Selection fixture path differs")
                modules = args[1:] if args and args[0] == "build" else None
                if not (args == ["env", "lean", "--version"]
                        or (modules is not None
                            and modules == sorted(set(modules))
                            and set(modules) <= {"P196.A", "P196.B", "P196.C", "P196.Renamed"})):
                    raise FullSuiteGuardError("Unexpected selection fixture arguments")
                if self._path(env.get("P196_SELECTION_LOG", ""), cwd) != root / "lake-calls.jsonl":
                    raise FullSuiteGuardError("Selection log escaped its fixture")
            else:
                delegated = args[2:] if args[:2] == ["-f", "lakefile.archive-serial.toml"] else args
                if delegated not in (["build"], ["build", "P196.A"], ["build", "fail"],
                                     ["build", "P196.Fixture"], ["env", "lean", "--version"]):
                    raise FullSuiteGuardError("Unexpected serial/action fixture arguments")
                if kind == "composite-action-recording-fixture":
                    self._same_owner([path, self._path(env.get("FIXTURE_LAKE_LOG", ""), cwd)])
            return kind
        if raw == self.raw["tools/archive_k7c003_diagnostic.py"]:
            prefix = "P196_LAKE_OBSERVER_"
            keys = {prefix + s for s in ("REAL_LAKE", "DIRECTORY", "ORIGINAL_PATH", "PATH_PRESENT")}
            if {k for k in env if k.startswith(prefix)} != keys:
                raise FullSuiteGuardError("Observer control-key set differs")
            directory = Path(env[prefix + "DIRECTORY"]).resolve()
            target = Path(env[prefix + "REAL_LAKE"]).resolve()
            self._same_owner([path, directory, target])
            if path != directory / "bin/lake":
                raise FullSuiteGuardError("Observer executable path differs")
            delegated_env = {k: v for k, v in env.items() if k not in keys}
            if env[prefix + "PATH_PRESENT"] == "1":
                delegated_env["PATH"] = env[prefix + "ORIGINAL_PATH"]
            elif env[prefix + "PATH_PRESENT"] == "0":
                delegated_env.pop("PATH", None)
            else:
                raise FullSuiteGuardError("Observer PATH presence is invalid")
            expected = self._resolve("lake", delegated_env, cwd)
            if expected != target:
                raise FullSuiteGuardError("Observer's preserved PATH targets a different program")
            child = self._lake(target, args, delegated_env, cwd, seen)
            return "pinned-observer-over-" + child
        try:
            text = raw.decode("utf-8")
        except UnicodeError as error:
            raise FullSuiteGuardError("Unbound executable named Lake") from error
        prefix = "#!/usr/bin/env python3\nCONFIG = "
        if not text.startswith(prefix):
            raise FullSuiteGuardError("Unbound executable named Lake")
        config_line, suffix = text[len(prefix):].split("\n", 1)
        config = ast.literal_eval(config_line)
        expected_keys = {
            "project", "profile_path", "profile_sha256", "original_sha256",
            "preparation_path", "preparation_sha256", "input_fingerprint",
            "selected_packages", "real_lake", "directory",
        }
        if (not isinstance(config, dict) or set(config) != expected_keys
                or text != prefix + repr(config) + "\n" + self.serial_suffix
                or suffix != self.serial_suffix):
            raise FullSuiteGuardError("Generated serial shim is not the exact pinned body")
        for name in ("project", "profile_path", "preparation_path", "real_lake", "directory"):
            if not isinstance(config[name], str) or not Path(config[name]).is_absolute():
                raise FullSuiteGuardError("Serial shim has a nonabsolute fixture path")
        project = Path(config["project"]).resolve()
        directory = Path(config["directory"]).resolve()
        target = Path(config["real_lake"]).resolve()
        self._same_owner([path, project, directory, target,
                          Path(config["profile_path"]), Path(config["preparation_path"])])
        original = (b'name = "p196"\nversion = "1.0.0"\n'
                    b'defaultTargets = ["P196"]\n\n[[lean_lib]]\n'
                    b'name = "P196"\nglobs = ["P196.+"]\n')
        prep = json.dumps({"input_fingerprint": "a" * 64,
                           "selected_packages": ["K7C003"]}).encode()
        if (path != directory / "bin/lake"
                or Path(config["profile_path"]) != project / "lakefile.archive-serial.toml"
                or Path(config["preparation_path"]) != project.parent / "archive-preparation.json"
                or config["input_fingerprint"] != "a" * 64
                or config["selected_packages"] != ["K7C003"]
                or config["original_sha256"] != _digest(original)
                or config["profile_sha256"] != _digest(b'weakLeanArgs = ["-DElab.async=false"]\n' + original)
                or config["preparation_sha256"] != _digest(prep)):
            raise FullSuiteGuardError("Serial shim constants escape the exact fixtures")
        # Tampered profile/config/preparation tests must reach the unchanged shim,
        # which rejects them itself before delegation. Do not simulate that result.
        delegated = (["-f", "lakefile.archive-serial.toml", *args]
                     if cwd == project and args and args[0] == "build" else args)
        child = self._lake(target, delegated, env, cwd, seen)
        return "pinned-serial-shim-over-" + child

    def _python(self, args, env, cwd):
        rest = list(args[1:])
        if rest[:1] == ["-B"]:
            rest.pop(0)
        if rest[:1] == ["-c"]:
            if len(rest) < 2:
                raise FullSuiteGuardError("Missing Python fixture body")
            body, tail = rest[1], rest[2:]
            if body in {"import time;time.sleep(60)", "import time;time.sleep(0.2)"} and not tail:
                return "fixed-synthetic-sleeper"
            if body == self.process_body:
                if tail not in (["literal $() argument", "0"], ["literal $() argument", "7"]):
                    raise FullSuiteGuardError("Synthetic binary-output fixture arguments differ")
                self._owner(cwd)
                return "fixed-binary-output-fixture"
            if body == self.writer:
                if len(tail) != 2:
                    raise FullSuiteGuardError("Synthetic writer arguments differ")
                self._same_owner([self._path(p, cwd) for p in tail])
                return "fixed-cancellation-writer-fixture"
            if body == self.parent:
                if len(tail) != 3 or tail[0] != self.writer:
                    raise FullSuiteGuardError("Nested synthetic writer differs")
                self._same_owner([self._path(p, cwd) for p in tail[1:]])
                return "fixed-nested-writer-fixture"
            if body == self.supervisor:
                if len(tail) != 3 or env.get("PYTHONPATH") != str(self.repo / "tools"):
                    raise FullSuiteGuardError("Synthetic supervisor import context differs")
                work, diagnostics = (self._path(p, cwd) for p in tail[:2])
                self._same_owner([work, diagnostics])
                command = json.loads(tail[2])
                if not isinstance(command, list) or not all(isinstance(p, str) for p in command):
                    raise FullSuiteGuardError("Synthetic supervised command is invalid")
                executable = self._resolve(command[0], env, work)
                self._system(executable, "python")
                kind = self._python(command, env, work)
                if kind not in {"fixed-binary-output-fixture", "fixed-nested-writer-fixture"}:
                    raise FullSuiteGuardError("Unexpected supervised child")
                return "fixed-supervisor-over-" + kind
            raise FullSuiteGuardError("Unbound inline Python program")
        if not rest or rest[0].startswith("-"):
            raise FullSuiteGuardError("Unbound Python entry mode")
        script = self._path(rest[0], cwd)
        tail = rest[1:]
        raw = script.read_bytes()
        if script == self.repo / "tools/check_composed_evidence.py":
            if raw != self.raw["tools/check_composed_evidence.py"]:
                raise FullSuiteGuardError("Read-only composed checker changed")
            if len(tail) < 2 or tail[0] != "--root":
                raise FullSuiteGuardError("Composed checker requires an owned root")
            root = self._path(tail[1], cwd)
            self._owner(root)
            remaining = tail[2:]
            while remaining:
                option = remaining.pop(0)
                if option == "--full-baseline-only":
                    continue
                if option != "--extension" or not remaining:
                    raise FullSuiteGuardError("Unexpected composed checker option")
                value = remaining.pop(0)
                if Path(value).is_absolute() or ".." in Path(value).parts:
                    raise FullSuiteGuardError("Composed fixture extension escapes its root")
            return "pinned-read-only-composed-fixture-checker"
        root = self._owner(script)
        if script.name != "verify.py" or script.parent.name != "tools":
            raise FullSuiteGuardError("Unbound Python script fixture")
        fixture = script.parent.parent
        text = raw.decode("utf-8")
        if text == self.canary:
            if (script.parent / "lean_source.py").read_text() != "CANARY = True\n":
                raise FullSuiteGuardError("Canary support differs")
            if tail and (len(tail) != 2 or tail[0] != "--report-json"):
                raise FullSuiteGuardError("Canary fixture options differ")
            if tail:
                self._same_owner([script, self._path(tail[1], cwd)])
            return "fixed-import-canary-fixture"
        if text in self.report_fixtures or text == self.sleep_verifier:
            if len(tail) != 2 or tail[0] != "--report-json":
                raise FullSuiteGuardError("Archive receipt fixture options differ")
            self._same_owner([script, self._path(tail[1], cwd)])
            if text in self.report_fixtures and cwd != fixture:
                raise FullSuiteGuardError("Report-copy fixture cwd differs")
            return "fixed-archive-report-or-timeout-fixture"
        canonical = self.raw["tools/verify.py"]
        if raw not in (canonical, canonical + b"\n# verifier changed\n"):
            raise FullSuiteGuardError("Canonical verifier fixture bytes differ")
        support = (script.parent / "lean_source.py").read_bytes()
        if support not in (self.raw["tools/lean_source.py"],
                           self.raw["tools/lean_source.py"] + b"\n# source checker changed\n"):
            raise FullSuiteGuardError("Canonical fixture support bytes differ")
        remaining, rules = list(tail), False
        while remaining:
            option = remaining.pop(0)
            if option == "--rules-only":
                rules = True
            elif option in {"--changed", "--report-json"} and remaining:
                value = remaining.pop(0)
                if option == "--changed":
                    if not re.fullmatch(r"[0-9a-f]{40}", value):
                        raise FullSuiteGuardError("Fixture changed-base identity is invalid")
                else:
                    self._same_owner([script, self._path(value, cwd)])
            else:
                raise FullSuiteGuardError("Unbound canonical fixture option")
        if rules:
            return "canonical-rules-only-fixture-no-build"
        if not root.name.startswith("p196-verify-selection-") or fixture != root:
            raise FullSuiteGuardError("Canonical build path is not the recording fixture")
        target = self._resolve("lake", env, fixture / "lean")
        if target != fixture / "bin/lake" or target.read_bytes() != self.selection_leaf.encode():
            raise FullSuiteGuardError("Canonical fixture lacks its exact failing Lake")
        return "canonical-selection-fixture-build-always-stops-before-replay"

    def _bash(self, args, env, cwd):
        if args[1:] != ["-e", "-c", self.action_shell]:
            raise FullSuiteGuardError("Only the exact synthetic composite verify block is allowed")
        root = self._owner(cwd)
        if cwd != root / "repository":
            raise FullSuiteGuardError("Composite fixture cwd differs")
        work = Path(env.get("ARCHIVE_WORK_DIR", "")).resolve()
        if (work != root / "package" or env.get("ARCHIVE_PACKAGE") != "K7C003"
                or env.get("FIXTURE_EXIT") not in {"0", "23"}
                or Path(env.get("FIXTURE_LAKE_LOG", "")) != work / "lake-calls.jsonl"):
            raise FullSuiteGuardError("Composite fixture environment differs")
        if (cwd / "tools/archive_serial_profile.py").read_bytes() != self.raw["tools/archive_serial_profile.py"]:
            raise FullSuiteGuardError("Composite profile copy changed")
        if (cwd / "tools/verify_archive.py").read_bytes() != self.action_verifier.encode():
            raise FullSuiteGuardError("Composite verifier is not the exact synthetic fixture")
        target = self._resolve("lake", env, cwd)
        if target != root / "real-bin/lake" or target.read_bytes() != self.action_leaf.encode():
            raise FullSuiteGuardError("Composite fixture delegates outside its recording leaf")
        self._system(self._resolve("python3", env, cwd), "python3")
        return "exact-composite-action-with-closed-synthetic-tools"

    def _fixture_git_config(self, directory):
        location = directory / ".git"
        if location.is_file():
            raise FullSuiteGuardError("Fixture Git worktree indirection is not allowed")
        gitdir = location if location.is_dir() else directory
        config = configparser.RawConfigParser(strict=False)
        path = gitdir / "config"
        if path.exists():
            config.read_string(path.read_text())
        for section in config.sections():
            low = section.lower()
            if low == "include" or low.startswith("includeif ") or low.startswith("url "):
                raise FullSuiteGuardError("Fixture Git config contains an external redirect")
            if low == "core":
                for option in ("sshcommand", "gitproxy", "fsmonitor"):
                    if config.has_option(section, option) and config.get(section, option):
                        raise FullSuiteGuardError("Fixture Git execution override: " + option)
        return config

    def _hook(self, directory):
        self._owner(directory)
        path = directory / "pre-push"
        raw = path.read_text()
        prefix = "#!/usr/bin/env python3\nimport sys\nrows = [line.split() for line in sys.stdin]\nexpected = "
        suffix = ("\nvalid = len(rows) == 1 and len(rows[0]) == 4 and "
                  "rows[0][2] == 'refs/heads/main' and rows[0][3] == expected\n"
                  "sys.exit(0 if valid else 1)\n")
        if not raw.startswith(prefix) or not raw.endswith(suffix):
            raise FullSuiteGuardError("Local Git hook is not the pinned expected-tip fixture")
        literal = raw[len(prefix):-len(suffix)]
        expected = ast.literal_eval(literal)
        if not isinstance(expected, str) or not re.fullmatch(r"[0-9a-f]{40}", expected):
            raise FullSuiteGuardError("Expected-tip fixture head is invalid")
        if raw != prefix + repr(expected) + suffix:
            raise FullSuiteGuardError("Expected-tip hook literal spelling differs")

    def _git(self, args, env, cwd):
        if (env.get("GIT_CONFIG_NOSYSTEM") != "1"
                or env.get("GIT_CONFIG_GLOBAL") != str(self.global_config)
                or self.global_config.read_bytes() != b""):
            raise FullSuiteGuardError("Git fixture lost its isolated global configuration")
        for key in ("GIT_DIR", "GIT_WORK_TREE", "GIT_COMMON_DIR", "GIT_INDEX_FILE",
                    "GIT_ALTERNATE_OBJECT_DIRECTORIES", "GIT_OBJECT_DIRECTORY", "GIT_CONFIG_COUNT"):
            if env.get(key):
                raise FullSuiteGuardError("Unexpected Git environment selector: " + key)
        rest = list(args[1:])
        directory = cwd
        hooks = None
        while rest and rest[0] in {"-C", "-c"}:
            flag = rest.pop(0)
            if not rest:
                raise FullSuiteGuardError("Incomplete Git prefix")
            value = rest.pop(0)
            if flag == "-C":
                directory = self._path(value, directory)
            else:
                key, separator, setting = value.partition("=")
                if not separator or key not in {"user.name", "user.email", "core.hooksPath",
                                                "advice.detachedHead"}:
                    raise FullSuiteGuardError("Unexpected Git per-command override")
                if key == "core.hooksPath":
                    hooks = self._path(setting, directory)
                    self._hook(hooks)
        if not rest:
            raise FullSuiteGuardError("Missing Git verb")
        verb, tail = rest[0], rest[1:]
        if any(a in {"--ext-diff", "--textconv"} or a.startswith(("--exec-path", "--config-env",
                                                                  "--upload-pack", "--receive-pack",
                                                                  "--output")) for a in tail):
            raise FullSuiteGuardError("Unexpected Git external-execution option")
        readonly = {"rev-parse", "rev-list", "ls-files", "ls-tree", "cat-file",
                    "show", "diff", "status", "merge-base"}
        if directory == self.repo and verb in readonly:
            if hooks is not None:
                raise FullSuiteGuardError("No hooks may be supplied for the real repository")
            return "read-only-pinned-repository-git"
        if verb == "init":
            options = list(tail)
            targets = []
            while options:
                value = options.pop(0)
                if value in {"-b", "--initial-branch"}:
                    if not options or options.pop(0) != "main":
                        raise FullSuiteGuardError("Unexpected fixture initial branch")
                elif value in {"-q", "--quiet", "--bare"}:
                    continue
                elif value.startswith("-"):
                    raise FullSuiteGuardError("Unexpected fixture git-init option")
                else:
                    targets.append(value)
            if len(targets) > 1:
                raise FullSuiteGuardError("Multiple Git initialization targets")
            target = self._path(targets[0], directory) if targets else directory
            self._owner(target)
            return "new-owned-fixture-git-init"
        root = self._owner(directory)
        config = self._fixture_git_config(directory)
        if verb in readonly:
            return "read-only-fixture-git"
        if verb == "config":
            if len(tail) != 2 or tail[0] not in {"user.name", "user.email"}:
                raise FullSuiteGuardError("Only local fixture author configuration is allowed")
            return "fixture-local-git-identity"
        if verb == "remote":
            if len(tail) != 3 or tail[:2] != ["add", "origin"]:
                raise FullSuiteGuardError("Only a local fixture origin may be added")
            target = self._path(tail[2], directory)
            if self._owner(target) != root or not (target / "HEAD").is_file():
                raise FullSuiteGuardError("Fixture origin is not its own local bare repository")
            return "fixture-local-bare-remote-registration"
        if verb in {"push", "ls-remote"}:
            section = 'remote "origin"'
            if not config.has_option(section, "url"):
                raise FullSuiteGuardError("No registered local fixture origin")
            url = config.get(section, "url")
            if "://" in url or re.match(r"[^/]+:", url):
                raise FullSuiteGuardError("External Git transport is forbidden")
            target = self._path(url, directory)
            if self._owner(target) != root or not (target / "HEAD").is_file():
                raise FullSuiteGuardError("Git transport leaves its own fixture")
            if config.has_option(section, "pushurl"):
                raise FullSuiteGuardError("Separate push URL is forbidden")
            if verb == "push":
                normalized = [x for x in tail if x != "--porcelain"]
                if (len(normalized) != 2 or normalized[0] != "origin"
                        or not re.fullmatch(r"[0-9a-f]{40}:refs/heads/main", normalized[1])):
                    raise FullSuiteGuardError("Unexpected fixture-local push")
            elif tail != ["--heads", "origin", "main"]:
                raise FullSuiteGuardError("Unexpected fixture-local advertisement")
            return "fixture-local-git-" + verb
        if verb not in {"add", "commit", "checkout", "rm", "write-tree", "commit-tree"}:
            raise FullSuiteGuardError("Unbound Git operation: " + verb)
        for value in tail:
            if value.startswith("/") and not _inside(Path(value).resolve(), root):
                raise FullSuiteGuardError("Git fixture argument escapes its owner")
        return "owned-fixture-git-" + verb

    def _operation(self, executable, argv, cwd, env):
        if not isinstance(argv, (list, tuple)) or not argv:
            raise FullSuiteGuardError("Only argument-vector subprocesses are allowed")
        args = [os.fsdecode(a) for a in argv]
        cwd = Path(os.getcwd() if cwd is None else os.fsdecode(cwd)).resolve()
        environment = self._environment(env)
        path = self._resolve(executable, environment, cwd)
        if path.name in {"lean", "lean4checker", "elan"}:
            raise FullSuiteGuardError("Mathematical compiler/checker/launcher is forbidden")
        if path.name == "lake" or str(path) in self.cc_outputs:
            return self._lake(path, args[1:], environment, cwd)
        for kind in ("python", "python3", "git", "jq", "cc", "bash"):
            if str(path) != self.system[kind]["path"]:
                continue
            self._system(path, kind)
            if kind in {"python", "python3"}:
                return self._python(args, environment, cwd)
            if kind == "git":
                return self._git(args, environment, cwd)
            if kind == "jq":
                if args[1:] != ["-r", self.jq_query]:
                    raise FullSuiteGuardError("Unbound jq expression")
                return "fixed-read-only-PR-array-query"
            if kind == "cc":
                return self._cc(args, cwd)
            return self._bash(args, environment, cwd)
        raise FullSuiteGuardError("Unbound executable: " + str(path))

    def audit(self, event, args):
        if not self.active or getattr(self.local, "busy", False):
            return
        relevant = {"subprocess.Popen", "os.exec", "os.posix_spawn", "os.spawn",
                    "os.system", "pty.spawn", "tempfile.mkdtemp",
                    "socket.connect", "socket.connect_ex", "socket.sendto",
                    "socket.bind", "urllib.Request"}
        if event not in relevant:
            return
        self.local.busy = True
        entry = {"event": event, "time": time.time()}
        try:
            entry["origin"] = self._origin()
            if event == "tempfile.mkdtemp":
                path = Path(os.fsdecode(args[0])).absolute()
                parent = path.parent.resolve()
                if path.exists() or path.is_symlink():
                    raise FullSuiteGuardError("Temporary directory was not fresh")
                ordinary = _inside(parent, self.fixture_parent)
                nested = any(_inside(parent, Path(p)) for p in self.roots)
                explicit = (parent == Path("/tmp")
                            and path.name.startswith(("p196-reconcile-test-", "p196-reconcile-pause-test-",
                                                       "p196-reconcile-gates-test-", "p196-publish-test-"))
                            and entry["origin"]["path"] == "tools/test_reconcile_consolidated_branches.py")
                shared_memory = (parent == Path("/dev/shm") and path.name.startswith("tmp")
                                 and entry["origin"]["path"] == "tools/test_serotine_extra_archive_manifests.py")
                if not (ordinary or nested or explicit or shared_memory):
                    raise FullSuiteGuardError("Unexpected temporary fixture root")
                self.roots[str(path)] = None
                return
            if event in {"socket.connect", "socket.connect_ex", "socket.sendto",
                         "socket.bind", "urllib.Request"}:
                entry["reason"] = "External network activity is outside this fixture suite"
                self.network.append(dict(entry))
                raise FullSuiteGuardError(entry["reason"])
            if event in {"os.system", "pty.spawn", "os.spawn"}:
                raise FullSuiteGuardError("Unbound process-launch mechanism")
            if event == "subprocess.Popen":
                executable, argv, cwd, env = args
            elif event in {"os.exec", "os.posix_spawn"}:
                executable, argv, env = args
                cwd = None
            else:
                raise FullSuiteGuardError("Unrecognized process audit event")
            entry["executable"] = os.fsdecode(executable)
            entry["argv_sha256"] = _digest(json.dumps(
                [os.fsdecode(a) for a in argv], ensure_ascii=False).encode())
            entry["cwd"] = str(Path(os.getcwd() if cwd is None else os.fsdecode(cwd)).resolve())
            entry["kind"] = self._operation(executable, argv, cwd, env)
            entry["status"] = "allowed-before-launch"
            self.allowed.append(entry)
        except Exception as error:
            entry["status"] = "blocked-before-launch"
            entry["reason"] = str(error)
            self.blocked.append(entry)
            raise FullSuiteGuardError(str(error)) from error
        finally:
            self.local.busy = False

    def finish(self):
        changed = []
        for rel, pin in BOUND_FILES.items():
            try:
                raw = (self.repo / rel).read_bytes()
                same = len(raw) == pin["bytes"] and _digest(raw) == pin["sha256"]
            except OSError:
                same = False
            if not same:
                changed.append(rel)
        self.data.update({
            "finished_at_unix": time.time(), "elapsed_seconds": time.time() - self.started,
            "allowed_operation_count": len(self.allowed),
            "blocked_operation_count": len(self.blocked),
            "fixture_roots": sorted(self.roots), "compiled_fixture_plans": self.cc_outputs,
            "observed_compiled_fixture_sha256": self.binaries,
            "changed_bound_sources": changed,
            "status": "allowed-fixture-boundary-complete" if not self.blocked and not changed
                      else "guard-or-source-integrity-failed",
            "suite_success_not_inferred": True,
        })
        output = self.evidence / "full-suite-process-guard.json"
        output.write_text(json.dumps(self.data, indent=2, sort_keys=True) + "\n")
        # The caller must use this component in a dedicated full-suite worker.
        # The hook remains active until that worker exits.
        tempfile.tempdir = self.previous_tempdir
        return self.data


def install(repository_root, evidence_root):
    """Install once in the unfiltered full-suite worker; return mutable audit data."""
    global _STATE
    if _STATE is not None:
        raise FullSuiteGuardError("Full-suite guard is already installed")
    guard = _Guard(repository_root, evidence_root)
    _STATE = guard
    sys.addaudithook(guard.audit)
    return guard.data


def finalize():
    """Return actual boundary observations; the caller separately supplies test results."""
    if _STATE is None:
        raise FullSuiteGuardError("Full-suite guard was not installed")
    return _STATE.finish()
