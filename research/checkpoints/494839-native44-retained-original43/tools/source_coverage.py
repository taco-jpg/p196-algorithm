"""Statement-level enrichment of the existing research catalog.

This module has no independent output or CLI ledger. The canonical sources.json
and FORMALIZATION_BACKLOG.md are generated only by research_catalog.py.
"""
from __future__ import annotations
from collections import defaultdict
import hashlib
import json
import os
from pathlib import Path
import re
import tempfile

ANNOTATION_PATH = "docs/catalog/coverage_annotations.json"
LABELS = re.compile(r"\b(?:LEAN[ -]VERIFIED|PAPER[ -]PROOF|COMPUTED|UNDECIDED|CONJECTURE)\b", re.I)
LINK = re.compile(r"\[([^\]\n]+)\]\(([^)\n]+)\)")
BANNER = re.compile(r"<!-- organization:coverage start -->.*?<!-- organization:coverage end -->\s*", re.S)
STATUS_MAP = {
    "registered_scope_documented": "registered-result",
    "mapped_subsets_review_remaining": "documented-formalized-subset",
    "paper_claims_need_mapping_or_formalization": "unformalized-or-unmatched",
    "computation_without_complete_lean_certificate": "computation-without-lean-mapping",
    "claimed_formalization_requires_scope_review": "linked-lean-coverage-needs-review",
    "audited_source_review_required": "linked-lean-coverage-needs-review",
    "open_problem_or_conjecture": "open-or-mixed-research",
    "corrected_source_do_not_formalize_original": "corrected-source-do-not-formalize-original",
    "unclassified_source_requires_review": "unclassified-research-needs-review",
    "historical_coverage_index": "navigation-or-maintenance",
    "navigation_only": "navigation-or-maintenance",
    "historical_alias": "source-cross-reference",
}


def atomic_write(path, value):
    """An interrupted/full-disk write must not truncate research or its index."""
    descriptor, temporary = tempfile.mkstemp(prefix=".p196-write-", dir=path.parent)
    try:
        with os.fdopen(descriptor, "w", encoding="utf-8", newline="") as handle:
            handle.write(value)
            handle.flush()
            os.fsync(handle.fileno())
        os.chmod(temporary, path.stat().st_mode & 0o777 if path.exists() else 0o644)
        os.replace(temporary, path)
    finally:
        Path(temporary).unlink(missing_ok=True)

class KeyMatcher:
    """Match whole project IDs within qualified names and module paths."""
    def __init__(self, keys):
        self.keys = set(keys)
        self.lengths = sorted({key.count(".") + 1 for key in self.keys})
        self.tokens = re.compile(r"[A-Za-z0-9_]+(?:[./-][A-Za-z0-9_]+)*")

    def findall(self, text):
        found = []
        for token in self.tokens.findall(text):
            if "." not in token and "/" not in token:
                if token in self.keys:
                    found.append(token)
                continue
            parts = re.split(r"[./]", token)
            for start in range(len(parts)):
                for length in self.lengths:
                    if start + length <= len(parts):
                        candidate = ".".join(parts[start:start + length])
                        if candidate in self.keys:
                            found.append(candidate)
        return found


def plain(value):
    return re.sub(r"\s+", " ", LINK.sub(r"\1", value).replace("`", "").replace("**", "")).strip()

def table_cells(line):
    cells, current, code, escaped = [], [], False, False
    for char in line.strip().strip("|"):
        if char == "`" and not escaped:
            code = not code
        if char == "|" and not escaped and not code:
            cells.append("".join(current).strip()); current = []
        else:
            current.append(char)
        escaped = char == "\\" and not escaped
    cells.append("".join(current).strip())
    return cells

def import_assessments(root, paths, annotation, package_pattern, source_bytes=None):
    by_stem = defaultdict(list)
    for p in paths:
        by_stem[p.stem].append(p.relative_to(root).as_posix())
    stem_pattern = KeyMatcher(by_stem)
    output = defaultdict(list)
    path_set = set(paths)
    for audit_name in annotation["coverage_documents"]:
        audit = root / audit_name
        if not audit.exists():
            raise ValueError(f"Missing coverage authority: {audit_name}")
        section = ""
        audit_text = (source_bytes[audit].decode("utf-8", errors="replace")
                      if source_bytes is not None and audit in source_bytes else audit.read_text())
        for line_number, line in enumerate(audit_text.splitlines(), 1):
            if line.startswith("#"):
                section = line.lstrip("# ")
            if not line.startswith("|"):
                continue
            cells = table_cells(line)
            if len(cells) < 2:
                continue
            first, targets = cells[0], set()
            for _, href in LINK.findall(first):
                if "://" in href or href.startswith("#"):
                    continue
                candidate = Path(os.path.normpath(audit.parent / href.split("#", 1)[0]))
                if candidate in path_set:
                    targets.add(candidate.relative_to(root).as_posix())
            if not targets:
                for stem in stem_pattern.findall(first):
                    targets.update(by_stem[stem])
            text = " | ".join(plain(c) for c in cells[1:])
            if not targets or not text:
                continue
            item = {"audit": audit_name, "line": line_number, "section": section,
                    "source_claim": plain(first), "assessment": text,
                    "referenced_packages": sorted(set(package_pattern.findall(text)))}
            for target in targets:
                if target != audit_name:
                    output[target].append(item)
    return output

def asserted_labels_in_line(line):
    """Filter label spans with the catalog's prefix/postfix negation rules.

    This helper does not decide whether a line is a declaration. Keep that
    opening-line restriction in declared_labels, without a circular catalog import.
    """
    cleaned = re.sub(r"[`*_]", "", line)
    found = set()
    for match in LABELS.finditer(cleaned):
        prefix = cleaned[:match.start()]
        clause = re.split(r"[;.!?]\s+|\bbut\b|\bhowever\b", prefix, flags=re.I)[-1]
        if re.search(r"\b(?:not(?!\s+only\b)|no(?![-‐‑–]go\b)|never|without)\b", clause, re.I):
            continue
        suffix = cleaned[match.end():]
        if re.match(r"\s+(?:is\s+|was\s+)?(?:not|never)\s+(?:claimed|asserted|established)", suffix, re.I):
            continue
        label = match.group(0).upper()
        found.add(label.replace(" ", "-") if label.startswith("LEAN") else label.replace("-", " "))
    return sorted(found)


def declared_labels(text):
    evidence = []
    for i, line in enumerate(BANNER.sub("", text).splitlines()[:18], 1):
        declaration = plain(line).lstrip("-*> ")
        is_status = re.match(r"(?:Labels?|Status)\s*:", declaration, re.I)
        is_leading_label = re.match(r"(?:LEAN[ -]VERIFIED|PAPER[ -]PROOF|COMPUTED|UNDECIDED|CONJECTURE)\b", declaration, re.I)
        is_claim_label = re.match(r"Claim\s*[:(].*(?:PAPER[ -]PROOF|LEAN[ -]VERIFIED|COMPUTED)", declaration, re.I)
        if not (is_status or is_leading_label or is_claim_label):
            continue
        if i > 8 and not is_status:
            continue
        found = asserted_labels_in_line(line)
        if found:
            evidence.append({"line_near_opening": i, "text": line.strip(), "labels": found})
    return sorted({label for row in evidence for label in row["labels"]}), evidence

def enrich_sources(root, sources, texts, projects):
    """Enrich canonical source records in place; return shared coverage metadata."""
    root = Path(root)
    annotation = json.loads((root / ANNOTATION_PATH).read_text())
    reviews = annotation.get("reviewed_sources", {})
    unknown = sorted({key for review in reviews.values() for key in review.get("packages", []) if key not in projects})
    if unknown:
        raise ValueError("Curated coverage names unknown projects: " + ", ".join(unknown))
    absent = sorted(set(reviews) - texts.keys())
    if absent:
        raise ValueError("Curated sources missing from the catalog: " + ", ".join(absent))
    matcher = KeyMatcher(projects)
    paths = [root / path for path in sorted(texts)]
    source_bytes = {root / path: text.encode("utf-8") for path, text in texts.items()}
    assessments = import_assessments(root, paths, annotation, matcher, source_bytes)
    navigation = set(annotation.get("navigation_only", []))
    for source in sources:
        path = source["path"]
        original = BANNER.sub("", texts[path])
        labels, evidence = declared_labels(original)
        direct = sorted(key for key in set(matcher.findall(original))
                        if f"lean/P196/{key.replace('.', '/')}/" in original or f"registry.d/{key}.json" in original
                        or f"P196.{key}." in original)
        review = reviews.get(path, {})
        rows = assessments.get(path, [])
        # Preserve the former literal-mention evidence, including negated labels.
        source["labels_mentioned"] = source.get("labels_mentioned", source.get("author_labels", []))
        source["author_labels"] = labels
        source["declared_labels"] = labels
        source["label_evidence"] = evidence
        source["explicit_registry_references"] = direct
        own = Path(path).stem if Path(path).stem in projects else None
        source["name_match_candidate_only"] = own
        source["existing_coverage_assessments"] = rows
        source["curated_review"] = review
        source["specific_remaining_obligations"] = review.get("remaining", [])
        source["complete_document_formalization_asserted"] = False
        source["source_sha256"] = hashlib.sha256(source_bytes[root / path]).hexdigest()
        source["claim_headings"] = [
            {"line_in_original_body": number, "text": line.strip()}
            for number, line in enumerate(original.splitlines(), 1)
            if re.match(r"^(?:#{1,6}\s+|\*\*)?(?:Theorem|Lemma|Proposition|Corollary|Conjecture|Claim)\b", line, re.I)
        ]
        source["candidate_projects"] = sorted(set(source.get("candidate_projects", [])) | set(direct)
                                              | {key for row in rows for key in row["referenced_packages"]}
                                              | set(review.get("packages", [])))
        candidate_evidence = source.setdefault("candidate_project_evidence", {})
        additions = [(key, "explicit-lean-reference") for key in direct]
        additions += [(key, f"coverage-audit:{row['audit']}:{row['line']}")
                      for row in rows for key in row["referenced_packages"]]
        additions += [(key, f"curated-review:{ANNOTATION_PATH}")
                      for key in review.get("packages", [])]
        for key, reason in additions:
            reasons = candidate_evidence.setdefault(key, [])
            if reason not in reasons:
                reasons.append(reason)
        requested = review.get("disposition")
        if requested:
            if requested not in STATUS_MAP:
                raise ValueError("Unknown curated disposition: " + requested)
            assessment = source.get("coverage_assessment", {}).get("assessment", "")
            # A mapped subset and a registered mixed source are compatible reviews.
            # Keep the explicit mixed classification and every remaining clause;
            # a newer correction disposition still takes precedence.
            if "**Registered mixed-claim source**" in assessment and requested in {
                    "mapped_subsets_review_remaining", "registered_scope_documented"}:
                source["status"] = "registered-result-with-separate-claims"
            elif requested == "registered_scope_documented":
                source["status"] = ("registered-draft" if source["status"].startswith("registered-draft")
                                    else "registered-result")
                if review.get("remaining"):
                    source["status"] += "-with-separate-claims"
            else:
                source["status"] = STATUS_MAP[requested]
        elif source["status"].startswith("registered-") and not source.get("coverage_assessment"):
            if "LEAN-VERIFIED" not in labels or own not in direct:
                source["status"] = "linked-lean-coverage-needs-review"
        if path in navigation:
            source["status"] = "navigation-or-maintenance"
    return {"coverage_authorities": annotation["coverage_documents"],
            "curated_review_count": len(reviews), "coverage_annotation_source": ANNOTATION_PATH,
            "canonical_claim_clusters": annotation.get("canonical_claim_clusters", [])}


def coverage_summary(source):
    """Render the existing backlog cell with its exact remaining clauses."""
    parts = []
    primary = source.get("coverage_assessment", {}).get("assessment")
    if primary:
        parts.append(primary)
    elif source.get("existing_coverage_assessments"):
        for row in source["existing_coverage_assessments"]:
            text = row["assessment"]
            if text not in parts:
                parts.append(text)
    review = source.get("curated_review", {})
    if review.get("correction_kind"):
        parts.append("Correction: " + review["correction_kind"])
    remaining = source.get("specific_remaining_obligations", [])
    if remaining:
        parts.append("Exact scope / remaining obligations: " + " ".join(remaining))
    if review.get("superseded_by"):
        parts.append("Later scoped sources: " + ", ".join(review["superseded_by"]) + ". Original evidence and bounds are retained.")
    if not parts:
        parts.append("Compare exact claims with registered endpoints; retain computation, conjecture and failure scope separately.")
    return " ".join(parts)
