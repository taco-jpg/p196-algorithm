#!/usr/bin/env python3
"""Fail-closed FiniteCopy custody interface for an inactive family-only preparation.

This file is not an original-byte reader or an intake validator. The exact
accepted source/object pins are retained in FINITE_COPY_ORIGINAL_CONTEXT.json.
A genuine descriptor, intake report and reviewed restoration implementation
must replace this pending interface before any activation.
"""
from pathlib import Path
import hashlib, json

HERE=Path(__file__).resolve().parent
COPY="P196.Actual196NongrowthAdjacency.FiniteSeparatedCopy"
CONTEXT_SHA="b09172753cd92c0909974e80a8bde0cc664e462f876ad3d2408a4000e127bf89"
CONTEXT_BYTES=4512
PENDING_STATUS="ORIGINAL_NATIVE_ACCEPTED_CUSTODY_PENDING"

def pending_context():
    path=HERE/"FINITE_COPY_ORIGINAL_CONTEXT.json"
    if not path.is_file() or path.is_symlink():
        raise RuntimeError("BLOCKED: FiniteCopy pending custody context is missing")
    raw=path.read_bytes()
    if len(raw)!=CONTEXT_BYTES or hashlib.sha256(raw).hexdigest()!=CONTEXT_SHA:
        raise RuntimeError("BLOCKED: FiniteCopy pending custody context changed")
    spec=json.loads(raw)
    if spec["schema"]!="p196-r126-finite-copy-original-context-pending-v1":
        raise RuntimeError("BLOCKED: unexpected FiniteCopy preparation context")
    if spec["record_kind"]!="PREPARATION_CONTEXT_NOT_INTAKE_DESCRIPTOR":
        raise RuntimeError("BLOCKED: pending context cannot be presented as an intake")
    if spec["module"]!=COPY or spec["status"]!=PENDING_STATUS:
        raise RuntimeError("BLOCKED: pending FiniteCopy status changed")
    if spec["custody_ready"] is not False or spec["reader_ready"] is not False:
        raise RuntimeError("BLOCKED: no authenticated FiniteCopy reader is present")
    if any(value is not None for value in spec["bindings"].values()):
        raise RuntimeError("BLOCKED: genuine FiniteCopy bindings need a reviewed reader successor")
    acquisitions=spec["original_artifact_acquisitions"]
    if any(acquisitions[key] is not None for key in ("prior","current","total")):
        raise RuntimeError("BLOCKED: original acquisition count is unresolved")
    if spec["no_build_fallback"] is not True:
        raise RuntimeError("BLOCKED: accepted FiniteCopy cannot be rebuilt")
    return spec

def validated_specs(scope):
    pending_context()
    raise RuntimeError("BLOCKED: accepted FiniteCopy original custody, acquisition count and reviewed restoration reader are pending")

def restore(here,context,evidence,closure,old,scope):
    if Path(here).resolve()!=HERE:
        raise RuntimeError("BLOCKED: unexpected FiniteCopy preparation directory")
    return validated_specs(scope)
