#!/usr/bin/env python3
"""Recover saved canonical rank values, with no graph, SCC, edge or raw query."""
from pathlib import Path, PurePosixPath
import argparse, array, gzip, hashlib, io, json, os, resource, signal, stat, sys, time, traceback, zipfile

def sha(data):
    return hashlib.sha256(data).hexdigest()

def file_sha(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda: stream.read(1048576), b""):
            h.update(block)
    return h.hexdigest()

def unique(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError("Duplicate JSON key: " + key)
        result[key] = value
    return result

def reject_constant(value):
    raise ValueError("Nonfinite JSON constant: " + value)

def parse(data):
    return json.loads(data, object_pairs_hook=unique, parse_constant=reject_constant)

def canon(value):
    return (json.dumps(value, sort_keys=True, indent=2) + "\n").encode()

def safe_name(name):
    assert isinstance(name, str) and name and "\\" not in name and "\x00" not in name
    p = PurePosixPath(name)
    assert not p.is_absolute() and not any(x in ("", ".", "..") for x in name.split("/"))
    assert p.as_posix() == name
    return p

def unpack_bounded(raw, limit):
    with gzip.GzipFile(fileobj=io.BytesIO(raw)) as stream:
        decoded = stream.read(limit + 1)
    assert len(decoded) <= limit
    return decoded

def u32(raw):
    assert len(raw) % 4 == 0
    out = array.array("I")
    assert out.itemsize == 4
    out.frombytes(raw)
    if sys.byteorder != "little":
        out.byteswap()
    return out

def u32_bytes(values):
    out = array.array("I", values)
    assert out.itemsize == 4
    if sys.byteorder != "little":
        out.byteswap()
    return out.tobytes()

def packed_pages(values, bits):
    pages, current, slot, page = [], 0, 0, 0
    for value in values:
        value = int(value)
        assert 0 <= value < 2**bits
        current |= value << (bits * slot)
        slot += 1
        if slot == 16:
            if current:
                pages.append([page, str(current)])
            page += 1
            slot, current = 0, 0
    if slot and current:
        pages.append([page, str(current)])
    # The existing Pages type has no empty constructor.
    return pages if pages else [[0, "0"]]

def page_value(pages, i, bits):
    return (pages.get(i // 16, 0) >> (bits * (i % 16))) & (2**bits - 1)

def materialize_inputs(archives, spec, out):
    selected, receipt = {}, {}
    for archive_spec in spec["archives"]:
        path = archives[archive_spec["key"]]
        assert path.stat().st_size == archive_spec["bytes"] and file_sha(path) == archive_spec["sha256"]
        wanted = {}
        for level in spec["levels"]:
            if level["depth"] in archive_spec["depths"]:
                for key in ("pruning", "vertices"):
                    if key in level:
                        item = level[key]
                        wanted[item["sha256"]] = item
        matches = {digest: [] for digest in wanted}
        with zipfile.ZipFile(path) as archive:
            infos = archive.infolist()
            names = [info.filename for info in infos]
            assert len(names) == len(set(names)) <= 20000
            assert sum(info.file_size for info in infos) <= 2 * 1024**3
            for info in infos:
                safe_name(info.filename)
                assert not info.is_dir() and stat.S_ISREG(info.external_attr >> 16)
                assert not info.flag_bits & 1
            # Exact whole-archive pins identify all bytes. Only the11 specified
            # saved data files are read; no archived Python/Lean file executes.
            for info in sorted(infos, key=lambda x: x.filename):
                if PurePosixPath(info.filename).name not in ("pruning_certificate.bin.gz", "vertices.json.gz"):
                    continue
                assert info.file_size <= 16 * 1024**2
                raw = archive.read(info)
                assert len(raw) == info.file_size
                digest = sha(raw)
                if digest not in wanted:
                    continue
                item = wanted[digest]
                assert len(raw) == item["bytes"]
                matches[digest].append(info.filename)
                if item["path"] in selected:
                    assert selected[item["path"]] == raw
                else:
                    selected[item["path"]] = raw
        assert all(matches.values()), ("Missing exact saved input", archive_spec["key"], matches)
        assert file_sha(path) == archive_spec["sha256"]
        receipt[archive_spec["key"]] = {
            "archive_sha256": archive_spec["sha256"], "bytes": archive_spec["bytes"],
            "matched_members": matches, "member_selection": "exact published SHA256 and length",
        }
    assert len(selected) == 11
    for relative, raw in selected.items():
        target = out.joinpath("inputs", *safe_name(relative).parts)
        target.parent.mkdir(parents=True, exist_ok=True)
        with target.open("xb") as stream:
            stream.write(raw)
        target.chmod(0o444)
    return selected, receipt

def base_row(i):
    t, rest = divmod(i, 722)
    digits, b = divmod(rest, 2)
    x, y = divmod(digits, 19)
    return (t, x, y, b)

def finite_row(row, depth):
    return (isinstance(row, list) and len(row) == depth + 2 and
            all(type(x) is int for x in row) and 0 <= row[0] < 304 and
            all(0 <= x < 19 for x in row[1:-1]) and row[-1] in (0, 1))

def emit(out, relative, raw, files):
    target = out.joinpath(*safe_name(relative).parts)
    target.parent.mkdir(parents=True, exist_ok=True)
    with target.open("xb") as stream:
        stream.write(raw)
    assert file_sha(target) == sha(raw)
    target.chmod(0o444)
    files[relative] = {"bytes": len(raw), "sha256": sha(raw)}
    return files[relative]

def lean_pages(pages):
    if len(pages) == 1:
        key, value = pages[0]
        return "(.leaf " + str(key) + " " + value + ")"
    middle = len(pages) // 2
    return ("(.split " + str(pages[middle][0]) + " " +
            lean_pages(pages[:middle]) + " " + lean_pages(pages[middle:]) + ")")

def lean_source(depth, N, K, pages):
    source = ("import P196.PackedRankData\n\n"
              "/-! Recovered saved rank literals, not a graph certificate.\n"
              "Complete successors must be checked using the production guarded rank.\n"
              "Intermediate retained lookup inverses remain separate obligations. -/\n"
              "namespace NeutralNineCap.RankDataRecovered.Depth" + str(depth) + "\n"
              "open P196.PackedRankData\nset_option autoImplicit false\n"
              "set_option Elab.async false\nset_option maxRecDepth 10000\n\n"
              "def n : Nat := " + str(N) + "\ndef k : Nat := " + str(K) + "\n\n"
              "def rankPages : Pages :=\n  " + lean_pages(pages["rank"]) + "\n\n"
              "def rawRank (i : Fin n) : Nat := read 21 rankPages i.val / 2\n"
              "def rawOut (i : Fin n) : Bool := decide (read 21 rankPages i.val % 2 = 0)\n")
    if depth < 7:
        source += ("\ndef keepPages : Pages :=\n  " + lean_pages(pages["keep_index"]) + "\n"
                   "\ndef keptPages : Pages :=\n  " + lean_pages(pages["kept_ids"]) + "\n\n"
                   "def kept (j : Fin k) : Fin n :=\n"
                   "  ⟨read 20 keptPages j.val % n, Nat.mod_lt _ (by decide)⟩\n\n"
                   "def candidateLookup (i : Fin n) : Option (Fin k) :=\n"
                   "  let a := read 16 keepPages i.val\n"
                   "  if h : 0 < a ∧ a ≤ k then some ⟨a-1, by omega⟩ else none\n")
    return (source + "\nend NeutralNineCap.RankDataRecovered.Depth" + str(depth) + "\n").encode()

def recover_level(level, selected, parent_kept_rows, out, files, expected7):
    depth, N, K = level["depth"], level["N"], level["K"]
    pruning = unpack_bounded(selected[level["pruning"]["path"]], 5 * N)
    assert len(pruning) == 5 * N
    old_rank, old_direction = u32(pruning[:4*N]), pruning[4*N:]
    assert all(bit in (0, 1) for bit in old_direction)
    assert sum(r == 0 for r in old_rank) == K
    assert max(old_rank) == level["removed"] == N - K
    if depth == 2:
        assert N == 304 * 19 * 19 * 2 and parent_kept_rows is None
        permutation = array.array("I", range(N))
        row_at = base_row
    else:
        raw_rows = unpack_bounded(selected[level["vertices"]["path"]], 256 * 1024**2)
        rows = parse(raw_rows)
        assert isinstance(rows, list) and len(rows) == N
        assert all(finite_row(row, depth) for row in rows)
        assert all(tuple(rows[i-1]) < tuple(rows[i]) for i in range(1, N))
        old_index = {tuple(row): i for i, row in enumerate(rows)}
        assert len(old_index) == N == 19 * len(parent_kept_rows)
        permutation, seen = array.array("I"), bytearray(N)
        for parent in parent_kept_rows:
            assert len(parent) == depth + 1
            for e in range(19):
                q = 19 * parent[-1] + e
                child = tuple(parent[:-1]) + (q // 2, q % 2)
                old_id = old_index[child]
                assert not seen[old_id]
                seen[old_id] = 1
                permutation.append(old_id)
        assert len(permutation) == N and all(seen)
        row_at = lambda i: tuple(rows[permutation[i]])
        del old_index, seen, raw_rows
    rank = array.array("I", (old_rank[j] for j in permutation))
    direction = bytes(old_direction[j] for j in permutation)
    kept_ids = array.array("I", (i for i, r in enumerate(rank) if r == 0))
    assert len(kept_ids) == K
    keep_index = array.array("I", [0]) * N
    for j, i in enumerate(kept_ids):
        keep_index[i] = j + 1
    next_kept_rows = [row_at(i) for i in kept_ids]
    prefix = "depth" + str(depth) + "/"
    arrays = {
        "rank": ("rank.u32", u32_bytes(rank)),
        "direction": ("direction.u8", direction),
        "keep_index": ("keep_index.u32", u32_bytes(keep_index)),
        "kept_ids": ("kept_ids.u32", u32_bytes(kept_ids)),
        "canonical_to_old": ("canonical_to_old.u32", u32_bytes(permutation)),
    }
    bindings = {}
    for key, (name, raw) in arrays.items():
        binding = emit(out, prefix + name, raw, files)
        bindings[key] = {"path": name, **binding}
        if depth == 7 and key in expected7:
            assert binding["bytes"] == expected7[key]["decoded_bytes"]
            assert binding["sha256"] == expected7[key]["decoded_sha256"], (
                "Complete depth7 array differs from original pilot anchor", key)
    codes = array.array("I", (2*r+d for r,d in zip(rank,direction)))
    pages = {"rank": packed_pages(codes, 21)}
    if depth < 7:
        pages["keep_index"] = packed_pages(keep_index, 16)
        pages["kept_ids"] = packed_pages(kept_ids, 20)
    for key, table in pages.items():
        bits, values = {"rank": (21,codes), "keep_index": (16,keep_index), "kept_ids": (20,kept_ids)}[key]
        lookup = {int(p): int(v) for p,v in table}
        assert len(lookup) == len(table)
        # Representation readback only; never an edge/rank-inequality check.
        assert all(page_value(lookup,i,bits) == value for i,value in enumerate(values))
        emit(out, prefix+key+".pages.json",
             canon({"bits":bits, "entries":len(values), "entries_per_page":16,
                    "zero_default":True, "pages":table}), files)
    lean = lean_source(depth,N,K,pages)
    lean_path = "lean/P196/NeutralNineCap/RankDataRecovered/Depth"+str(depth)+".lean"
    emit(out,lean_path,lean,files)
    metadata = {
        "depth":depth, "N":N, "K":K, "arrays":bindings,
        "page_counts":{key:len(value) for key,value in pages.items()},
        "lean_source":lean_path, "lean_source_sha256":sha(lean),
        "compiler_status":"NOT_RUN", "all_saved_values_pulled_back_by_bijection":True,
        "depth7_original_array_anchors_checked":depth==7,
        "CSR_SCC_or_raw_output_read":False, "original_canonical_manifest_recreated":False,
        "pending_proofs":["all actual candidateSuccessors checks using production guarded rank"]+
            (["all retained lookup inverse checks"] if depth<7 else []),
    }
    emit(out,prefix+"recovery.json",canon(metadata),files)
    return next_kept_rows,metadata


EXPECTED_PINS_SHA256 = "b45b78e25feede663421fe66ac02517f093f840560d805ff6a06c413e091ad96"

def configure_limits():
    affinity = sorted(os.sched_getaffinity(0))
    assert affinity
    os.sched_setaffinity(0, {affinity[0]})
    resource.setrlimit(resource.RLIMIT_AS, (8 * 1024**3, 8 * 1024**3))
    resource.setrlimit(resource.RLIMIT_CPU, (300, 305))
    def timeout(signum, frame):
        raise TimeoutError("Saved-data recovery exceeded its bounded execution limit")
    signal.signal(signal.SIGALRM, timeout)
    signal.signal(signal.SIGXCPU, timeout)
    signal.alarm(360)
    return {"cpu_affinity": [affinity[0]], "address_space_bytes": 8 * 1024**3,
            "cpu_soft_seconds": 300, "cpu_hard_seconds": 305, "wall_seconds": 360}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("hosted", "depth4", "depth57", "pins", "out"):
        parser.add_argument("--" + key, required=True)
    args = parser.parse_args()
    assert not sys.flags.optimize, "Assertions must not be disabled"
    out = Path(args.out).absolute()
    assert not os.path.lexists(out), "Use a new isolated output directory"
    pins_path = Path(args.pins).resolve(strict=True)
    raw_pins = pins_path.read_bytes()
    assert sha(raw_pins) == EXPECTED_PINS_SHA256
    spec = parse(raw_pins)
    assert spec["schema"] == "e8-rank-value-recovery-v1"
    assert [x["depth"] for x in spec["levels"]] == list(range(2, 8))
    assert [(x["N"], x["K"]) for x in spec["levels"]] == [
        (219488, 4156), (78964, 12497), (237443, 20130),
        (382470, 36945), (701955, 40603), (771457, 40603)]
    archives = {key: Path(getattr(args, key)).resolve(strict=True)
                for key in ("hosted", "depth4", "depth57")}
    assert len(set(archives.values())) == 3
    source_path = Path(__file__).resolve(strict=True)
    source_bytes = source_path.read_bytes()
    out.mkdir(parents=True)
    files = {}
    started = {
        "schema": 1, "status": "STARTED_DATA_RECOVERY_ONLY",
        "source_sha256": sha(source_bytes), "pins_sha256": sha(raw_pins),
        "started_unix_seconds": time.time(),
        "archives": {key: str(value) for key, value in archives.items()},
        "graph_SCC_raw_normalization_or_edge_query": False,
        "compiler_or_checker_invoked": False, "p196_status": "UNDECIDED",
    }
    emit(out, "source/recover_saved_rank_values.py", source_bytes, files)
    emit(out, "source/input_pins.json", raw_pins, files)
    emit(out, "STARTED.json", canon(started), files)
    receipt = {**started, "status": "FAILED_OR_INTERRUPTED", "completed_levels": []}
    began = time.monotonic()
    exit_code = 1
    try:
        receipt["limits"] = configure_limits()
        selected, intake = materialize_inputs(archives, spec, out)
        for relative, raw in selected.items():
            files["inputs/" + relative] = {"bytes": len(raw), "sha256": sha(raw)}
        emit(out, "INPUTS_READBACK.json", canon(intake), files)
        parent = None
        for level in spec["levels"]:
            parent, result = recover_level(
                level, selected, parent, out, files, spec["depth7_expected_decoded"])
            receipt["completed_levels"].append({
                "depth": result["depth"], "N": result["N"], "K": result["K"],
                "recovery_sha256": files["depth"+str(result["depth"])+"/recovery.json"]["sha256"],
                "compiler_status": "NOT_RUN"})
            print("RECOVERED_VALUES", result["depth"], result["N"], result["K"],
                  result["lean_source_sha256"], flush=True)
        for archive_spec in spec["archives"]:
            path = archives[archive_spec["key"]]
            assert path.stat().st_size == archive_spec["bytes"]
            assert file_sha(path) == archive_spec["sha256"]
        assert pins_path.read_bytes() == raw_pins
        assert source_path.read_bytes() == source_bytes
        for relative, expected in files.items():
            path = out.joinpath(*safe_name(relative).parts)
            assert path.stat().st_size == expected["bytes"]
            assert file_sha(path) == expected["sha256"]
        receipt["status"] = "PASS_EXACT_SAVED_VALUES_AND_PACKING_ONLY"
        receipt["all_six_levels_recovered"] = True
        receipt["original_depth7_decoded_array_anchors_match"] = True
        receipt["original_extractor_or_manifest_recreated"] = False
        receipt["complete_Lean_edge_and_lookup_checks"] = "NOT_RUN"
        exit_code = 0
    except BaseException as error:
        receipt["error"] = {"type": type(error).__name__, "message": str(error)}
        receipt["traceback"] = traceback.format_exc()
        print(receipt["traceback"], file=sys.stderr, flush=True)
    finally:
        signal.alarm(0)
        receipt["elapsed_wall_seconds"] = time.monotonic() - began
        receipt["returncode"] = exit_code
        receipt["files_produced_before_receipt"] = len(files)
        emit(out, "EXECUTION.json", canon(receipt), files)
        manifest = {"schema": 1, "status": receipt["status"], "files": files,
                    "manifest_excludes_itself": True}
        emit(out, "files.json", canon(manifest), {})
    print(json.dumps({"status": receipt["status"], "returncode": exit_code,
                      "execution_sha256": file_sha(out/"EXECUTION.json"),
                      "manifest_sha256": file_sha(out/"files.json")}, sort_keys=True),
          flush=True)
    return exit_code

if __name__ == "__main__":
    raise SystemExit(main())
