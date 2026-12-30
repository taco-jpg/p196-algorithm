#!/usr/bin/env python3
"""Check Markdown links against the current repository, without network access.

Usage: python3 tools/check_references.py --check
       python3 tools/check_references.py --json /tmp/reference-audit.json

Checks tracked and new nonignored Markdown, TeX, HTML, BibTeX and UTF-8 plain-text
records, including generated indexes. Plain-text numerical bracket expressions
are not hyperlinks; binary records and CSV data are not parsed as prose.
Fenced/indented code, inline code and TeX math are excluded. Relative Markdown
links, reference definitions and HTML href/src attributes are checked. Markdown
heading fragments use GitHub-style slugs; explicit HTML ids and source line
anchors are accepted. Bare external URLs are inventoried but not asserted reachable.
Live-main links to this GitHub repository are checked locally; immutable historical
URLs remain provenance. Literal paths are audited separately, allowing both root-
relative and source-relative reproduction paths. Historical paths written as code
are not treated as clickable local links. Script-generated URLs and full Markdown
renderer behavior require separate review. TeX keys, archived Markdown, explicit
historical dispositions and dated external receipts are included. The CLI fails
for broken active links or unresolved literal paths lacking a recorded disposition.
"""
from __future__ import annotations
import argparse
import collections
from concurrent.futures import ThreadPoolExecutor
import html
from html.parser import HTMLParser
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from urllib.parse import unquote, urlsplit


def blank(text: str) -> str:
    return ''.join('\n' if char == '\n' else ' ' for char in text)


def prose_only(text: str, preserve_inline: bool = False, *, inline: bool | None = None) -> str:
    """Preserve line numbers while excluding non-prose Markdown regions."""
    if inline is not None:
        preserve_inline = not inline
    lines = []
    fence = None
    indented, previous_blank, list_context = False, True, False
    for line in text.splitlines(keepends=True):
        match = re.match(r'^ {0,3}(`{3,}|~{3,})', line)
        if match:
            token = match.group(1)
            if fence is None:
                fence = (token[0], len(token))
            elif token[0] == fence[0] and len(token) >= fence[1]:
                fence = None
            lines.append(blank(line))
        elif fence:
            lines.append(blank(line))
        elif line.startswith(('    ', '\t')) and (indented or previous_blank and not list_context):
            indented = True
            lines.append(blank(line))
        else:
            if line.strip():
                indented = False
                if re.match(r'^ {0,3}(?:[-*+]|\d+[.)])\s', line): list_context = True
                elif not line.startswith((' ', '\t')): list_context = False
            lines.append(line)
        previous_blank = not line.strip()
    text = ''.join(lines)
    text = re.sub(r'<!--.*?-->', lambda m: blank(m.group()), text, flags=re.S)
    # Match equal-length backtick runs in linear time, including code that
    # contains shorter backtick runs. Unclosed runs remain literal prose.
    runs = []
    for match in re.finditer(r'`+', text) if not preserve_inline else ():
        before = match.start() - 1
        escapes = 0
        while before >= 0 and text[before] == "\\":
            escapes += 1
            before -= 1
        if escapes % 2 == 0:
            runs.append(match)
    next_same, last = {}, {}
    for index in range(len(runs) - 1, -1, -1):
        length = len(runs[index].group())
        if length in last:
            next_same[index] = last[length]
        last[length] = index
    pieces, cursor, index = [], 0, 0
    while index < len(runs):
        if index not in next_same:
            index += 1
            continue
        closing = next_same[index]
        start, end = runs[index].start(), runs[closing].end()
        pieces.extend((text[cursor:start], blank(text[start:end])))
        cursor, index = end, closing + 1
    pieces.append(text[cursor:])
    text = ''.join(pieces)
    for pattern in (r'\\\[.*?\\\]', r'\\\(.*?\\\)', r'\$\$.*?\$\$', r'(?<!\\)\$(?!\$)[^\n$]+(?<!\\)\$'):
        text = re.sub(pattern, lambda m: blank(m.group()), text, flags=re.S)
    return text


class HTMLReferences(HTMLParser):
    """Read actual static attributes, not HTML examples inside JavaScript."""
    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.links, self.anchors = [], set()

    def handle_starttag(self, tag, attrs):
        for key, value in attrs:
            if value is None: continue
            if key in ('href', 'src', 'action', 'poster'): self.links.append((self.getpos()[0], value, 'html-' + key))
            if key == 'id' or tag == 'a' and key == 'name': self.anchors.add(value)

    handle_startendtag = handle_starttag


def html_references(text):
    parser = HTMLReferences()
    parser.feed(text)
    return parser


def bare_urls(text):
    for number, line in enumerate(text.splitlines(), 1):
        for match in re.finditer(r'https?://[^\s<>"\'`]+', line):
            url, previous = match.group(), None
            # A Markdown link may be followed by ':', or by ').**' at the
            # end of an emphasized sentence. Remove surrounding punctuation
            # repeatedly, retaining balanced URI parentheses and underscores.
            while url != previous:
                previous = url
                url = re.sub(r'(?<=[)\].,;:!?])(?:\*{1,3}|_{1,3})$', '', url).rstrip('.,;:')
                for closing, opening in ((')', '('), (']', '['), ('}', '{')):
                    while url.endswith(closing) and url.count(closing) > url.count(opening): url = url[:-1]
            if url: yield number, url, 'bare-url'


def destinations(text: str):
    """Yield (line, destination, syntax) for actual prose link destinations."""
    url_prose = prose_only(text, preserve_inline=True)
    text = prose_only(text)
    hits = []
    for match in re.finditer(r'^ {0,3}\[(?!\^)[^\]\n]+\]:\s*(?:<([^>\n]+)>|(\S+))', text, re.M):
        hits.append((match.start(), match.group(1) or match.group(2), 'reference'))
    for match in re.finditer(r'(?<!\\)!?\[[^\]\n]*\]\(', text):
        start = match.end()
        depth, index = 1, start
        while index < len(text) and depth:
            char = text[index]
            if char == '\\':
                index += 2
                continue
            if char == '(':
                depth += 1
            elif char == ')':
                depth -= 1
            index += 1
        if depth:
            continue  # Not a completed Markdown link.
        raw = text[start:index - 1].strip()
        if raw.startswith('<') and '>' in raw:
            destination = raw[1:raw.index('>')]
        else:
            destination = re.split(r'\s+[\"\']', raw, maxsplit=1)[0].strip()
        if destination:
            hits.append((match.start(), destination, 'inline'))
    found = {}
    for position, destination, kind in sorted(set(hits)):
        number = text.count('\n', 0, position) + 1
        found[number, destination] = (number, destination, kind)
    for record in html_references(text).links:
        found.setdefault(record[:2], record)
    for record in bare_urls(url_prose):
        found.setdefault(record[:2], record)
    yield from sorted(found.values())


def heading_anchors(text: str) -> set[str]:
    explicit = set(re.findall(r'\b(?:id|name)\s*=\s*[\"\']([^\"\']+)[\"\']', text, re.I))
    # Keep inline code text when deriving headings; GitHub includes it in the slug.
    lines, fence = [], None
    for line in text.splitlines():
        match = re.match(r'^ {0,3}(`{3,}|~{3,})', line)
        if match:
            token = match.group(1)
            if fence is None:
                fence = (token[0], len(token))
            elif token[0] == fence[0] and len(token) >= fence[1]:
                fence = None
            lines.append('')
        else:
            lines.append('' if fence else line)
    headings = []
    for index, line in enumerate(lines):
        match = re.match(r'^ {0,3}#{1,6}\s+(.+?)(?:\s+#+\s*)?$', line)
        if match:
            headings.append(match.group(1))
        elif index and re.fullmatch(r' {0,3}(?:=+|-+)\s*', line) and lines[index - 1].strip():
            headings.append(lines[index - 1].strip())
    counts = collections.Counter()
    for title in headings:
        title = re.sub(r'!?\[([^\]]+)\]\([^)]*\)', r'\1', title)
        title = html.unescape(re.sub(r'<[^>]+>', '', title)).lower()
        slug = ''.join(char for char in title if char.isalnum() or char in ' _-').replace(' ', '-')
        number = counts[slug]
        counts[slug] += 1
        explicit.add(slug if number == 0 else f'{slug}-{number}')
    return explicit


def markdown_files(root: Path) -> list[Path]:
    command = ['git', '-C', str(root), 'ls-files', '--cached', '--others', '--exclude-standard', '-z', '--', '*.md', '*.markdown', '*.html', '*.htm']
    result = subprocess.run(command, check=True, capture_output=True)
    paths = {root / name.decode('utf-8') for name in result.stdout.split(b'\0') if name}
    def existing(path): return path if path.is_file() else None
    with ThreadPoolExecutor(max_workers=16) as pool:
        return sorted(path for path in pool.map(existing, sorted(paths)) if path is not None)


def literal_paths(text):
    for number, line in enumerate(text.splitlines(), 1):
        for match in re.finditer(r'`([^`\n]+)`', line):
            path = match.group(1).strip()
            if re.match(r'^(?:\./)?(?:lean|reports|results|calculation|sprint|research|reproduction|archive|archives|tools|docs|chain_hunt_[^/ ]+)/', path):
                if not any(char in path for char in (' ', '<', '>', '*', '{', '}', '|', ';', '=', '$')):
                    yield number, path


def check(root: Path, progress: bool = False) -> dict:
    from reference_audit_support import audit
    report = audit(root, destinations, heading_anchors, prose_only, html_references, bare_urls, progress=progress)
    problems = {
        "missing-path": "missing path", "missing-archive-path": "missing archive path",
        "missing-anchor": "missing document heading/id",
        "missing-line-anchor": "source line anchor out of range",
        "outside-repository": "path escapes repository",
        "undefined-tex-key": "undefined TeX citation/reference",
        "nonportable-file-uri": "nonportable file URI", "malformed-url": "malformed URL",
    }
    report["errors"] = [dict(row, url=row["target"], syntax=row["kind"], problem=problems[row["status"]])
                        for row in report["references"] if row["status"] in problems]
    report["markdown_files"] = sum(report["document_types"].get(ext, 0) for ext in (".md", ".markdown"))
    report["html_files"] = sum(report["document_types"].get(ext, 0) for ext in (".html", ".htm"))
    report["plain_text_files"] = report["document_types"].get(".txt", 0)
    # Preserve the public API's distinction between navigation and literal
    # provenance. The CLI also requires unresolved literals to be dispositioned.
    literal_kinds = {"source-path", "git-ref", "tex-citation", "tex-label"}
    report["local_links"] = sum(row["kind"] not in literal_kinds
                               and not row["status"].startswith("external-")
                               and row["status"] not in {"non-file-uri", "nonportable-file-uri"}
                               for row in report["references"])
    report["external_links_not_network_checked"] = sum(row["status"].startswith("external-")
                                                       for row in report["references"])
    report["resolved_literal_paths"] = sum(row["kind"] == "source-path"
                                           and row["status"] in {"resolved", "archive-member", "historical-path-mapped", "historical-migration-reference"}
                                           for row in report["references"])
    report["unresolved_literal_paths"] = [dict(row, path=row["target"],
        classification="unresolved literal provenance; an explicit disposition is required before the CLI passes")
        for row in report["references"] if row["status"] == "unresolved-literal-path"]
    report["limitations"] = ["No new network reachability assertion.",
        "Script-generated URLs and destinations are outside static parsing.",
        "Dated external retrieval receipts establish availability or limitations, not mathematical truth.",
        "Heading rules model common GitHub Markdown; this is not a complete Markdown renderer."]
    return report


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--check', action='store_true', help='check navigation and explicit source paths (the default)')
    parser.add_argument('--write', action='store_true', help='refresh reference, external URL and checkpoint inventories')
    parser.add_argument('--root', type=Path, default=Path(__file__).resolve().parent.parent, help=argparse.SUPPRESS)
    parser.add_argument('--json', type=Path, help='write the full check result as JSON')
    args = parser.parse_args()
    report = check(args.root.resolve(), progress=True)
    if args.write:
        from reference_audit_support import write_outputs
        write_outputs(report)
    if args.json:
        args.json.write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    for error in report['errors']:
        print(f"{error['source']}:{error['line']}: {error['problem']}: {error['url']}")
    for row in report['unresolved_literal_paths']:
        print(f"{row['source']}:{row['line']}: unresolved literal provenance: {row['path']}")
    print(f"[references] {report['document_count']} documents + {report['archived_document_count']} archived Markdown documents; {report['reference_count']} references; {len(report['errors'])} error(s); {len(report['unresolved_literal_paths'])} unresolved literal path(s)")
    print(json.dumps(report["status_counts"], sort_keys=True))
    return 1 if report['errors'] or report['unresolved_literal_paths'] else 0


if __name__ == '__main__':
    sys.exit(main())
