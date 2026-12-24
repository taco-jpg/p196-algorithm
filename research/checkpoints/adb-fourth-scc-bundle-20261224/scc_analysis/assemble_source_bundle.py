"""Assemble reviewed Lean source bytes; never invoke Lean or numerical analysis."""
from pathlib import Path
import difflib
import hashlib
import json
import re


def sha(data):
    return hashlib.sha256(data).hexdigest()


def assemble(root, leaf, sources, imports, expected_public_count):
    root = Path(root)
    target = root / "lean_env/P196/NeutralNineCap" / leaf
    target.parent.mkdir(parents=True, exist_ok=True)
    assert not target.exists(), "Never overwrite a frozen bundle"
    output = ("\n".join("import " + module for module in imports) + "\n\n").encode()
    sections, originals, private_names, macro_names, public_names = [], [], [], [], []
    for path, expected_hash in sources:
        path = Path(path)
        data = path.read_bytes()
        assert sha(data) == expected_hash, path
        originals.append(data)
        lines = data.splitlines(keepends=True)
        split = 0
        while split < len(lines) and lines[split].startswith(b"import "):
            split += 1
        removed = b"".join(lines[:split])
        body = b"".join(lines[split:])
        assert not re.search(rb"^import ", body, re.M)
        text = body.decode()
        private_names += re.findall(r"^private theorem ([^\s:]+)", text, re.M)
        macro_names += re.findall(r'^macro "([^"]+)"', text, re.M)
        section_public = re.findall(r"^theorem ([^\s:]+)", text, re.M)
        public_names += section_public
        output += ("-- Bundled unchanged source section: " + path.stem + "\n").encode()
        begin = len(output)
        output += body
        end = len(output)
        output += b"\n"
        sections.append({"source_path": str(path), "source_sha256": sha(data),
                         "source_body_begin_byte": len(removed),
                         "source_body_sha256": sha(body),
                         "removed_imports": removed.decode().splitlines(),
                         "target_begin_byte": begin, "target_end_byte_exclusive": end,
                         "byte_identical_section_body": True,
                         "public_declarations": section_public, "identifier_renames": {}})
    assert len(private_names) == len(set(private_names)), "Private identifier collision"
    assert len(macro_names) == len(set(macro_names)), "Macro identifier collision"
    assert len(public_names) == len(set(public_names)) == expected_public_count
    for section in sections:
        segment = output[section["target_begin_byte"]:section["target_end_byte_exclusive"]]
        assert sha(segment) == section["source_body_sha256"]
    with target.open("xb") as handle:
        handle.write(output)
    diff = "".join(difflib.unified_diff(
        b"\n".join(originals).decode().splitlines(keepends=True),
        output.decode().splitlines(keepends=True),
        fromfile="reviewed-source-concatenation/" + leaf,
        tofile="bundled-candidate/" + leaf))
    (root / (target.stem + ".assembly.diff")).write_text(diff)
    result = {"target_path": str(target), "target_sha256": sha(output), "bytes": len(output),
              "imports": imports, "sections": sections, "public_declarations": public_names,
              "private_name_collisions": [], "macro_name_collisions": [],
              "identifier_renames": {}, "status": "SOURCE_ONLY_UNCOMPILED",
              "Lean_executed": False, "numerical_query_executed": False}
    (root / (target.stem + ".assembly.json")).write_text(json.dumps(result, indent=2) + "\n")
    return result
