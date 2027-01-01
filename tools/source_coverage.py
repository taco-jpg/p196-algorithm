"""Statement-level enrichment of the existing research catalog.

This module has no independent output or CLI ledger. The canonical sources.json.gz
and FORMALIZATION_BACKLOG.md are generated only by research_catalog.py.
"""
from __future__ import annotations
from collections import defaultdict
import copy
import hashlib
import json
import os
from pathlib import Path
import re
import tempfile

from physical_migration import load_migration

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


def resolve_reference(reference, migration):
    """Resolve an exact current navigation reference; retain its fragment."""
    if not isinstance(reference, str) or "://" in reference:
        return reference
    path, separator, fragment = reference.partition("#")
    prefix = "./" if path.startswith("./") else ""
    name = path.removeprefix("./")
    if name not in migration.moves:
        return reference
    return prefix + migration.resolve(name) + (separator + fragment if separator else "")


def read_annotations(root, migration=None):
    """Map navigation fields without rewriting historical review provenance."""
    root = Path(root)
    migration = migration if migration is not None else load_migration(root)
    annotation = json.loads((root / migration.resolve(ANNOTATION_PATH)).read_text())
    if not migration.present:
        return annotation
    result = copy.deepcopy(annotation)
    for field in ("coverage_documents", "navigation_only"):
        if field in result:
            result[field] = [resolve_reference(path, migration) for path in result[field]]
    reviews = {}
    for path, review in result.get("reviewed_sources", {}).items():
        current = migration.resolve(path)
        if current in reviews:
            raise ValueError("Duplicate migrated source review: " + current)
        if "evidence" in review:
            review["evidence"] = [resolve_reference(item, migration) for item in review["evidence"]]
        # parallel_review_provenance.source_path identifies an immutable review.
        reviews[current] = review
    result["reviewed_sources"] = reviews
    for cluster in result.get("canonical_claim_clusters", []):
        for field in ("sources", "evidence"):
            if field in cluster:
                cluster[field] = [resolve_reference(path, migration) for path in cluster[field]]
    return result


def resolve_document_link(root, document, href, migration):
    """Use a physical relative link, or its exact pre-migration counterpart."""
    href = href.split("#", 1)[0].strip("<>")
    if not href or "://" in href or Path(href).is_absolute():
        return None
    moves = document_moves(root, migration)
    former = {new: old for old, new in moves.items()}
    fallback = None
    for source in (document, migration.original_path(document), former.get(document, document)):
        name = os.path.normpath(str(Path(source).parent / href))
        if name == ".." or name.startswith("../") or Path(name).is_absolute():
            continue
        if fallback is None:
            fallback = name
        if (Path(root) / name).is_file():
            return name
        current = migration.resolve(moves.get(name, name))
        if (Path(root) / current).is_file():
            return current
    return fallback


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

def is_registry_count_row(cells):
    """A registry bundle's module/endpoint totals are not source assessments."""
    if len(cells) < 3:
        return False
    registry_link = any(re.search(r"(?:^|/)lean/registry(?:\.d/|\.json)", href)
                        for _, href in LINK.findall(cells[0]))
    return registry_link and all(re.fullmatch(r"[0-9]+", plain(cell).replace(",", ""))
                                 for cell in cells[1:])

def document_moves(root, migration=None):
    """Resolve exact historical Markdown aliases without replacing the canonical map."""
    root = Path(root)
    receipt = root / "docs/audit/preservation_changes.json"
    if not receipt.is_file():
        return {}
    migration = migration if migration is not None else load_migration(root)
    moves = {}
    destinations = set()
    value = json.loads(receipt.read_text())
    rows = value.get("document_aliases", value.get("path_mappings", []))
    if not isinstance(rows, list):
        raise ValueError("Invalid document alias array")
    for row in rows:
        old, new = row["original_prefix"], row["current_prefix"]
        if not isinstance(old, str) or not isinstance(new, str):
            raise ValueError("Invalid document move path")
        if not old.endswith(".md"):
            continue  # Directory moves remain the canonical preservation gate's responsibility.
        if any(value.startswith("/") or "\\" in value or "\0" in value
               or any(part in {"", ".", ".."} for part in value.split("/"))
               for value in (old, new)):
            raise ValueError("Invalid document move path")
        if old in moves or new in destinations or old in destinations or new in moves or old == new:
            raise ValueError(f"Ambiguous document move: {old} -> {new}")
        if migration.present and migration.resolve(old) != new:
            raise ValueError(f"Document move disagrees with canonical preservation: {old} -> {new}")
        moves[old] = new
        destinations.add(new)
    return moves


def import_assessments(root, paths, annotation, package_pattern, source_bytes=None, migration=None):
    migration = migration if migration is not None else load_migration(root)
    former = {new: old for old, new in document_moves(root, migration).items()}
    by_stem = defaultdict(list)
    for p in paths:
        current = p.relative_to(root).as_posix()
        by_stem[p.stem].append(current)
        for original in (migration.original_path(current), former.get(current, current)):
            if Path(original).stem != p.stem and current not in by_stem[Path(original).stem]:
                by_stem[Path(original).stem].append(current)
    stem_pattern = KeyMatcher(by_stem)
    output = defaultdict(list)
    path_set = set(paths)
    for audit_name in annotation["coverage_documents"]:
        audit = root / audit_name
        if not audit.exists():
            raise ValueError(f"Missing coverage authority: {audit_name}")
        section = ""
        previous_targets = set()
        audit_text = (source_bytes[audit].decode("utf-8", errors="replace")
                      if source_bytes is not None and audit in source_bytes else audit.read_text())
        for line_number, line in enumerate(audit_text.splitlines(), 1):
            if line.startswith("#"):
                section = line.lstrip("# ")
                previous_targets = set()
            if not line.startswith("|"):
                continue
            cells = table_cells(line)
            if len(cells) < 2 or is_registry_count_row(cells):
                continue
            first, targets = cells[0], set()
            if plain(first).casefold() == "source statement" or all(
                    re.fullmatch(r":?-+:?", cell.replace(" ", "")) for cell in cells):
                continue
            for _, href in LINK.findall(first):
                if "://" in href or href.startswith("#"):
                    continue
                name = resolve_document_link(root, audit_name, href, migration)
                candidate = root / name if name else None
                if candidate in path_set:
                    targets.add(candidate.relative_to(root).as_posix())
            if not targets:
                for stem in stem_pattern.findall(first):
                    targets.update(by_stem[stem])
            if not targets and re.match(r"Same source\b", plain(first), re.I):
                targets = previous_targets.copy()
            text = " | ".join(plain(c) for c in cells[1:])
            if not targets or not text:
                continue
            previous_targets = targets.copy()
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
    structural declaration restriction in declared_labels, without a circular catalog import.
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
    """Keep affirmative source/claim declarations, including section headings.

    The source may label a later theorem or a finite experiment separately.
    Such a label is scoped evidence, not complete-document formalization.
    Incidental references, negations and fenced command examples do not label
    the enclosing source merely because they contain the same words.
    """
    evidence = []
    fence = None
    for i, line in enumerate(BANNER.sub("", text).splitlines(), 1):
        stripped = line.lstrip()
        marker = re.match(r"(`{3,}|~{3,})", stripped)
        if marker:
            if fence is None: fence = marker.group(1)[0]
            elif fence == marker.group(1)[0]: fence = None
            continue
        if fence or stripped.startswith(">") or not LABELS.search(line):
            continue
        declaration = plain(line).lstrip()
        declaration = re.sub(r"^(?:#{1,6}\s+|[-*+]\s+|\d+[.)]\s+)", "", declaration)
        is_heading = bool(re.match(r"#{1,6}\s+", stripped))
        is_status = bool(re.match(
            r"(?:(?:Claim|Proof|Result|Current)\s+)?(?:Labels?|Status|Scope)\b[^:.]{0,60}[:.]", declaration, re.I))
        is_status = is_status or bool(re.search(
            r"\b(?:Labels?(?: used)?|(?:Report|Claim) label)\s*:\s*"
            r"(?:LEAN[ -]VERIFIED|PAPER[ -]PROOF|COMPUTED|UNDECIDED)", declaration, re.I))
        if i <= 18 and not declaration.casefold().startswith("all labels"):
            is_status = is_status or bool(re.search(r"\b(?:Labels?(?: used)?|Result)\s*:", declaration, re.I))
        is_leading = bool(re.match(
            r"(?:LEAN[ -]VERIFIED|PAPER[ -]PROOF|COMPUTED|UNDECIDED|CONJECTURE)\b", declaration, re.I))
        is_claim = bool(re.match(
            r"(?:The\s+)?(?:(?:desired|target|proposed|required|current|all[- ]time)\s+)*"
            r"(?:Claim|Theorem|Lemma|Proposition|Corollary)\b", declaration, re.I)
            and re.search(r"[:(.].*(?:PAPER[ -]PROOF|LEAN[ -]VERIFIED|COMPUTED|UNDECIDED)", declaration, re.I))
        is_claim = is_claim or bool(re.match(
            r"(?:(?:[A-Z]+\d+|Current|The)\s+)?(?:Goal|Target|Results?)\b[^:(]{0,60}[:(]"
            r".*(?:PAPER[ -]PROOF|COMPUTED|UNDECIDED)", declaration, re.I))
        first_bold = re.match(r"(?:\d+[.)]\s+|[-+]\s+)?\*\*(.*?)\*\*", stripped)
        is_bold_claim = bool(first_bold and LABELS.search(first_bold.group(1)))
        is_self_description = bool(re.search(
            r"\bThis is (?:an? )?(?:conditional )?(?:PAPER[ -]PROOF|COMPUTED|UNDECIDED)\b", declaration, re.I))
        is_self_description = is_self_description or bool(re.search(
            r"\b(?:(?:The|This|Our) (?:finite )?(?:result|theorem|claim|lemma)|All results(?: below)?) "
            r"(?:is|are) (?:PAPER[ -]PROOF|COMPUTED|UNDECIDED)\b|"
            r"\bThe PAPER[ -]PROOF applies\b|\b(?:Report|Claim) label "
            r"(?:PAPER[ -]PROOF|COMPUTED|UNDECIDED)\b", declaration, re.I))
        is_open_status = bool(re.search(
            r"\b(?:remain(?:s)?|still|stays?|is) UNDECIDED\b|\bStatus UNDECIDED\b|\bUNDECIDED\s*:",
            declaration, re.I))
        if not (is_heading or is_status or (is_leading and i <= 8) or is_claim or is_bold_claim or is_self_description or is_open_status):
            continue
        found = asserted_labels_in_line(declaration)
        if found:
            evidence.append({"line_in_original_body": i, "text": line.strip(), "labels": found,
                             "declaration_kind": "heading" if is_heading else "status" if is_status else "scoped claim"})
    return sorted({label for row in evidence for label in row["labels"]}), evidence

def project_reference_index(projects, origins=None, migration=None):
    """Bind explicit references to registered identities, independent of layout.

    A project ID is metadata: it need not name a module directory or a registry
    filename. Shared modules may legitimately identify more than one contract.
    A general reference to the legacy registry does not identify every project.
    """
    owners = defaultdict(set)
    for project, entry in projects.items():
        modules = (set(entry.get("modules", [])) | set(entry.get("roots", []))
                   | set(entry.get("endpoint_modules", {}).values()))
        for module in modules:
            owners[module].add(project)
            if migration is not None:
                current = "lean/" + module.replace(".", "/") + ".lean"
                original = migration.original_path(current)
                if original.startswith("lean/") and original.endswith(".lean"):
                    owners[original[5:-5].replace("/", ".")].add(project)
        for endpoint in entry.get("endpoints", []):
            # A bare global name can also be an ordinary prose word. Qualified
            # endpoint names supply explicit attribution without that guess.
            if "." in endpoint:
                owners[endpoint].add(project)
        origin = (origins or {}).get(project)
        if origin and origin != "lean/registry.json":
            references = {origin}
            if migration is not None:
                references.add(migration.original_path(origin))
            for reference in references:
                owners[reference.replace("/", ".")].add(project)
                if reference.startswith("lean/"):
                    owners[reference[len("lean/"):].replace("/", ".")].add(project)
    return KeyMatcher(owners), owners


def enrich_sources(root, sources, texts, projects, origins=None, migration=None):
    """Enrich canonical source records in place; return shared coverage metadata."""
    root = Path(root)
    migration = migration if migration is not None else load_migration(root)
    annotation_path = migration.resolve(ANNOTATION_PATH)
    annotation = read_annotations(root, migration)
    reviews = annotation.get("reviewed_sources", {})
    unknown = sorted({key for review in reviews.values() for key in review.get("packages", []) if key not in projects})
    if unknown:
        raise ValueError("Curated coverage names unknown projects: " + ", ".join(unknown))
    absent = sorted(set(reviews) - texts.keys())
    if absent:
        raise ValueError("Curated sources missing from the catalog: " + ", ".join(absent))
    for cluster in annotation.get("canonical_claim_clusters", []):
        unknown_packages = set(cluster.get("canonical_packages", [])) - projects.keys()
        missing_sources = set(cluster.get("sources", [])) - texts.keys()
        if unknown_packages or missing_sources:
            raise ValueError(f"Invalid canonical claim cluster {cluster['id']}: "
                             f"unknown packages={sorted(unknown_packages)}, missing sources={sorted(missing_sources)}")
    matcher = KeyMatcher(projects)
    reference_matcher, reference_owners = project_reference_index(projects, origins, migration)
    paths = [root / path for path in sorted(texts)]
    source_bytes = {root / path: text.encode("utf-8") for path, text in texts.items()}
    assessments = import_assessments(root, paths, annotation, matcher, source_bytes, migration)
    navigation = set(annotation.get("navigation_only", []))
    former = {new: old for old, new in document_moves(root, migration).items()}
    for source in sources:
        path = source["path"]
        original = BANNER.sub("", texts[path])
        labels, evidence = declared_labels(original)
        direct = sorted({project for reference in reference_matcher.findall(original)
                         for project in reference_owners[reference]})
        review = reviews.get(path, {})
        rows = assessments.get(path, [])
        # Preserve the former literal-mention evidence, including negated labels.
        source["labels_mentioned"] = source.get("labels_mentioned", source.get("author_labels", []))
        source["author_labels"] = labels
        source["declared_labels"] = labels
        source["label_evidence"] = evidence
        source["explicit_registry_references"] = direct
        original_stem = Path(former.get(path, migration.original_path(path))).stem
        own = original_stem if original_stem in projects else Path(path).stem if Path(path).stem in projects else None
        source["name_match_candidate_only"] = own
        source["existing_coverage_assessments"] = rows
        source["curated_review"] = review
        source["specific_remaining_obligations"] = review.get("remaining", [])
        source["open_research_separate_from_formalization"] = review.get("open_research", [])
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
        additions += [(key, f"curated-review:{annotation_path}")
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
            elif (requested == "registered_scope_documented"
                  and source["status"] == "documented-formalized-subset"
                  and "**Registered scope reviewed**" not in assessment):
                # A scope annotation does not close a separately recorded missing
                # source claim. Preserve exact reviewed completion when explicit.
                pass
            elif requested == "registered_scope_documented":
                source["status"] = ("registered-draft" if source["status"].startswith("registered-draft")
                                    else "registered-result")
                if review.get("remaining"):
                    source["status"] += "-with-separate-claims"
            else:
                source["status"] = STATUS_MAP[requested]
            source["classification_basis"] = (
                "Explicit reviewed disposition in " + annotation_path + ": " + requested +
                "; exact remaining obligations and open constructions are recorded separately.")
        elif (source["status"].startswith("registered-") and not source.get("coverage_assessment")
              and not source.get("origin_mappings")):
            # A filename alone is a candidate; a direct module/registry reference
            # establishes a scoped relationship without requiring label typography.
            if own not in direct:
                source["status"] = "linked-lean-coverage-needs-review"
                source["classification_basis"] = (
                    "Same-name candidate without a direct module/registry reference; "
                    "statement correspondence requires review.")
        if path in navigation:
            source["status"] = "navigation-or-maintenance"
            source["classification_basis"] = "Navigation-only source in maintained coverage annotations."
    return {"coverage_authorities": annotation["coverage_documents"],
            "curated_review_count": len(reviews), "coverage_annotation_source": annotation_path,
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
    if source.get("open_research_separate_from_formalization"):
        parts.append("Open construction, separate from formalization: " +
                     " ".join(source["open_research_separate_from_formalization"]))
    if review.get("superseded_by"):
        parts.append("Later scoped sources: " + ", ".join(review["superseded_by"]) + ". Original evidence and bounds are retained.")
    if not parts:
        parts.append("Compare exact claims with registered endpoints; retain computation, conjecture and failure scope separately.")
    return " ".join(parts)
