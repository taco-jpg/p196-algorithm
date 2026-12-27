#!/usr/bin/env python3
"""Collect complete retained local text inputs; no provider or native execution."""
import argparse
import hashlib
import json
from pathlib import Path


def pin(text):
    b = text.encode()
    return {"bytes": len(b), "sha256": hashlib.sha256(b).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(b)).encode() + b"\0" + b).hexdigest()}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--root", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    native = args.root / "research_cache/spatial_seven_nine_ten_native/classifier/attempt1"
    work = native / "work/P196"
    paths = {
        "history/Original.lean.txt": work / "Actual196NongrowthAdjacency/ZeroGapNongrowingSpatialSevenNineTenIncoming.lean",
        "ImportedAudit.lean.txt": native / "ImportedAudit.lean",
        "history/OriginalEndpoints.json": native / "ENDPOINTS.json",
        "history/RESULT.json": native / "RESULT.json",
        "history/compile.json": native / "evidence/compile.json",
        "history/compile.log": native / "evidence/compile.log",
        "history/ACTIVATION.json": native / "ACTIVATION.json",
        "history/dependency-reuse.json": native / "evidence/dependency-reuse.json",
        "context/ReviewedPreimage.lean.txt": args.root / "research_cache/nongrowing_seven_nine_ten_preimage/ElevenFiveFourNongrowingSevenNineTenPreimage.lean.txt",
        "context/ReviewedPreimageReview.json": args.root / "research_cache/nongrowing_seven_nine_ten_preimage_review/REVIEW.json",
        "context/OriginalSourceReview.json": args.root / "research_cache/root179_spatial_seven_nine_ten_review/run1/REVIEW.json",
        "context/Foundation.lean.txt": work / "Foundations/LychrelDigitSums.lean",
    }
    files = {}
    for name, path in paths.items():
        text = path.read_bytes().decode("utf-8")
        files[name] = {"origin_path": str(path), "pin": pin(text), "content": text}
    expected = {
        "history/Original.lean.txt": "8365a45421f3f4a6541142c290f9c481a202d458",
        "ImportedAudit.lean.txt": "a950288f604f1985e57e0dfbf9a7ebf030f76125",
        "context/ReviewedPreimage.lean.txt": "16e3f8085ab69721ce82af089fa87f31c7fc8fd4",
        "context/ReviewedPreimageReview.json": "adf655c8b9070c096fbcafba2696cd3d868f7ebe",
        "context/OriginalSourceReview.json": "54c239b90dd4d4b9f805207da284441c2fd39b21",
        "context/Foundation.lean.txt": "8a865176625283648a8a20dd2411ed77670eb0a2",
    }
    for name, sha in expected.items():
        assert files[name]["pin"]["git_blob"] == sha, name
    result = {
        "schema": "p196-complete-proof-scope-repair-inputs-v1",
        "status": "RETAINED_TEXT_DATA_ONLY",
        "original_object_absent_at_collection": not (work / "Actual196NongrowthAdjacency/ZeroGapNongrowingSpatialSevenNineTenIncoming.olean").exists(),
        "native_actions": 0, "provider_original_acquisitions": 0, "ref_actions": 0,
        "files": files,
    }
    assert result["original_object_absent_at_collection"]
    text = json.dumps(result, indent=2, ensure_ascii=False) + "\n"
    args.out.write_bytes(text.encode())
    print(json.dumps({"output": str(args.out), "pin": pin(text), "files": len(files)}))


if __name__ == "__main__":
    main()
