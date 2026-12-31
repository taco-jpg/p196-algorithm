"""Verify four immutable historical texts whose published names end in .json.

The exact original bytes remain retained. These are one JavaScript helper and
three Markdown handoffs/reports, never parsed JSON or fresh mathematical
acceptance. Unknown paths still use the caller's ordinary JSON parser.
"""
import hashlib
from pathlib import Path
import stat

BINDINGS = {
  "research/checkpoints/2fda-native-symbolic/checkpoint162_local074_preparation/c2-emitted-word-window/peer/bindingHelper.json": {
    "bytes": 5654,
    "sha256": "dc1d6aca40c9527f2a1a1562c89180f7282103ded15af47849aef5d923daf216",
    "git_blob": "32ed0088d1ad9b6c41724afc7d2d910a05147988",
    "format": "javascript",
    "first_line": "function buildWindowPeerBindings(contractPacket,targetPacket,H){"
  },
  "research/checkpoints/494839-native51-cp455/packet/HANDOFF.json": {
    "bytes": 3099,
    "sha256": "cf264faa08ec4c629343d47dbf5d1f049192b3fe30c4c0df51058dd6b7138628",
    "git_blob": "bdc81a81cc1dc592bf4e1d390e5c1326a6de2478",
    "format": "markdown",
    "first_line": "# Native51 unactivated handoff"
  },
  "research/checkpoints/494839-native51-measured-cp456/recovery/HANDOFF.json": {
    "bytes": 1811,
    "sha256": "bfe4edf20dc4a3151398e73d789f87c4bdfa31f31fe58dc51ceb40c103836ae3",
    "git_blob": "22eb73f5ac3a89f2f134d9a5d787140ebee5cfd2",
    "format": "markdown",
    "first_line": "# Original51 read-only evidence recovery"
  },
  "research/checkpoints/direct196-5c8c/terminal-three-ci/history/PrefixCylinderAncestry.original-receipt.json": {
    "bytes": 4722,
    "sha256": "f5dd937557dd2da4206f3ea63b23d13b172854e24351998ea2c91c30932f5548",
    "git_blob": "102991f86d519a9d5d8b987397b113138926a2e4",
    "format": "markdown",
    "first_line": "# Checked mathematical checkpoint: 5 of 9 two-clock overflow-palindrome prefix cylinders excluded on actual196"
  }
}

def require(condition, message):
    if not condition:
        raise ValueError(message)

def identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(
                b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()}

def inspect(name, *, root):
    """Return None for unrecognized paths; recognized errors remain fatal."""
    if name not in BINDINGS:
        return None
    binding = BINDINGS[name]
    root = Path(root).resolve(strict=True)
    path = root / name
    require(path.resolve() == path and not path.is_symlink(),
            "Historical text path is a symlink or alias: " + name)
    info = path.stat()
    require(stat.S_ISREG(info.st_mode) and not (info.st_mode & 0o111),
            "Historical text is not regular Git mode100644: " + name)
    require(info.st_size == binding["bytes"],
            "Historical text exact size differs: " + name)
    with path.open("rb") as handle:
        raw = handle.read(binding["bytes"] + 1)
    require(identity(raw) == {k: binding[k] for k in ("bytes", "sha256", "git_blob")},
            "Historical text exact identity differs: " + name)
    text = raw.decode("utf-8")
    require(text.splitlines()[0] == binding["first_line"],
            "Historical text format header differs: " + name)
    require((binding["format"] == "markdown" and text.startswith("# ")) or
            (binding["format"] == "javascript" and
             text.startswith("function buildWindowPeerBindings(")),
            "Unreviewed historical text format: " + name)
    return {"path": name, "status": "verified-retained-nonjson-text",
            "format": binding["format"], "published_extension": ".json",
            "identity": identity(raw), "parsed_as_json": False,
            "content_executed": False, "compiler_acceptance_claimed": False,
            "qualification": "Exact original text with a historically incorrect "
                             "extension; no alteration, JSON claim, or proof rerun."}
