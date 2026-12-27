"""Build one fixed seed100 relation from the unchanged complete native encoder.
This module does not invoke a solver. Its build entry point remains unexecuted.
"""
from __future__ import annotations
import argparse
import hashlib
import json
import shutil
from pathlib import Path
from seed100_common import (CASE, STATES, VENDOR, checkpoint_word, identity,
                            load_vendor, read_scope, require, write_json_new)
from seed100_catalog import add_catalog_trie
from seed100_root_units import add_root_row_bounds

MAX_VARIABLES = 2_000_000
MAX_CLAUSES = 30_000_000
MAX_BODY_BYTES = 1024 * 1024 * 1024

class GlobalRowsComplete(Exception):
    pass

class ClauseSpool:
    def __init__(self, output):
        self.output = output
        self.count = 0
        self.bytes = 0
        self.maximum_literal = 0
        self.digest = hashlib.sha256()

    def append(self, row):
        require(isinstance(row, list) and 0 < len(row) <= 64, "bounded clause")
        require(all(type(x) is int and 0 < abs(x) <= MAX_VARIABLES for x in row), "literal bounds")
        data = (" ".join(map(str, row)) + " 0\n").encode("ascii")
        require(self.count < MAX_CLAUSES and self.bytes + len(data) <= MAX_BODY_BYTES, "CNF size bound")
        self.output.write(data)
        self.digest.update(data)
        self.count += 1
        self.bytes += len(data)
        self.maximum_literal = max(self.maximum_literal, max(map(abs, row)))

def build(scope_path, vendor_directory, output_directory):
    scope, scope_pin = read_scope(scope_path)
    output = Path(output_directory)
    output.mkdir(parents=True, exist_ok=False)
    modules = load_vendor(vendor_directory)
    native = modules["synth.py"]
    folded = modules["folded.py"]

    class GlobalEncoder(native.Enc):
        def v(self, *key):
            # The first nonemptiness variable is allocated only after every
            # original one-hot, closure and safety clause has been appended.
            if key and key[0] == "N":
                require(key == ("N", 1, 0), "exact end-of-global-rows sentinel")
                self.global_rows_complete = True
                raise GlobalRowsComplete()
            require(key and key[0] in ("d", "f", "Rc", "X", "Rs"), "unexpected global atom family")
            value = self.pool.id(key)
            require(value <= MAX_VARIABLES, "variable cap")
            return value

    # Exact original __init__ fields, with a streaming append-only clause sink.
    # The original Enc.build(False) body is called without edits.
    encoder = object.__new__(GlobalEncoder)
    encoder.b, encoder.k, encoder.partial = 10, STATES, False
    encoder.R = 19
    encoder.Z = folded.end_letters(10)
    encoder.S = [s for s in folded.states(10) if s != folded.INVALID]
    encoder.pool = native.IDPool()
    encoder.global_rows_complete = False
    body_path = output / "clauses.body"
    with body_path.open("xb") as handle:
        spool = ClauseSpool(handle)
        encoder.cl = spool
        try:
            encoder.build(False)
        except GlobalRowsComplete:
            pass
        require(encoder.global_rows_complete, "global encoder must stop at exact nonemptiness boundary")
        require(len(encoder.S) == 45 and len(encoder.Z) == 11, "original native alphabets")
        global_rows = spool.count
        global_variables = encoder.pool.top
        global_sha256 = spool.digest.copy().hexdigest()

        pairs, center_digit = checkpoint_word()
        trie = add_catalog_trie(encoder, spool, folded, scope_path, scope, pairs, center_digit)
        # Append only after the entire previous global/Catalog/seed clause sequence.
        root_units = add_root_row_bounds(encoder, spool)
        require(root_units["unit_clauses"] == scope["root_row_units"]["unit_clauses"]
                and root_units["new_variables"] == 0, "exact root-unit extension")
        total_rows = spool.count
        total_body_bytes = spool.bytes
        body_sha256 = spool.digest.hexdigest()

    trie_pin = write_json_new(output / "catalog_trace.json", trie)
    variable_count = encoder.pool.top
    require(spool.maximum_literal <= variable_count, "all literals have allocated variables")
    variable_map = [[i, encoder.pool.obj(i)] for i in range(1, variable_count + 1)]
    variable_pin = write_json_new(output / "variables.json", variable_map)
    header = f"p cnf {variable_count} {total_rows}\n".encode("ascii")
    with (output / "query.cnf").open("xb") as dst, body_path.open("rb") as src:
        dst.write(header)
        shutil.copyfileobj(src, dst, length=1024 * 1024)
    cnf_digest = hashlib.sha256()
    cnf_bytes = 0
    with (output / "query.cnf").open("rb") as src:
        for block in iter(lambda: src.read(1024 * 1024), b""):
            cnf_digest.update(block)
            cnf_bytes += len(block)
    require(cnf_bytes == len(header) + total_body_bytes, "complete DIMACS preservation")
    result = {
        "schema": "d64b-seed100-catalog-root171-build-result-v1",
        "case": CASE, "scope": scope_pin, "base": 10, "states": STATES,
        "partial": False, "symmetry_breaking": False,
        "global_encoder_body_unchanged": True,
        "global_clause_count": global_rows, "global_variable_count": global_variables,
        "global_clause_body_sha256": global_sha256,
        "seed_clause_count": 1,
        "propagation_clause_count": total_rows - global_rows - 1 - root_units["unit_clauses"],
        "root_row_units": root_units,
        "root_row_units_authority": scope["root_row_units"],
        "catalog_rows": scope["global_catalog"]["rows"],
        "catalog_trace": trie_pin,
        "catalog_prefix_nodes": trie["prefix_nodes"],
        "catalog_unique_words": trie["unique_words"],
        "catalog_negative_units": trie["negative_unit_count"],
        "catalog_implications": trie["implication_clause_count"],
        "variables": variable_count, "clauses": total_rows,
        "seed": {"pairs": pairs, "center_digit": center_digit,
                 "canonical_center_coefficient": 2 * center_digit, "time": 100},
        "query_cnf": {"bytes": cnf_bytes, "sha256": cnf_digest.hexdigest()},
        "clauses_body": {"bytes": total_body_bytes, "sha256": body_sha256},
        "variable_map": variable_pin, "vendor": VENDOR,
        "solver_calls": 0, "orbit_steps_computed": 0,
        "result_status": "CNF_ONLY_NO_SATISFIABILITY_CLAIM"
    }
    write_json_new(output / "build_result.json", result)
    return result

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--scope", required=True)
    parser.add_argument("--vendor", required=True)
    parser.add_argument("--out", required=True)
    args = parser.parse_args()
    build(args.scope, args.vendor, args.out)

if __name__ == "__main__":
    main()
