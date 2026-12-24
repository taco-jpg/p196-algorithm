#!/usr/bin/env python3
"""Check Markdown links against the current repository, without network access.

Usage: python3 tools/check_references.py --check
       python3 tools/check_references.py --json /tmp/reference-audit.json

Checks tracked and untracked (not ignored) Markdown, including generated indexes.
Fenced/indented code, inline code and TeX math are excluded. Relative Markdown
links, reference definitions and HTML href/src attributes are checked. Markdown
heading fragments use GitHub-style slugs; explicit HTML ids and source line
anchors are accepted. External URLs are counted but not asserted reachable.
Historical paths written as code are provenance, not clickable local links.
"""
from __future__ import annotations
import argparse
import collections
import html
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from urllib.parse import unquote, urlsplit


def blank(text: str) -> str:
    return ''.join('\n' if char == '\n' else ' ' for char in text)


def prose_only(text: str) -> str:
    """Preserve line numbers while excluding non-prose Markdown regions."""
    lines = []
    fence = None
    for line in text.splitlines(keepends=True):
        match = re.match(r'^ {0,3}(`{3,}|~{3,})', line)
        if match:
            token = match.group(1)
            if fence is None:
                fence = (token[0], len(token))
            elif token[0] == fence[0] and len(token) >= fence[1]:
                fence = None
            lines.append(blank(line))
        elif fence or line.startswith(('    ', '\t')):
            lines.append(blank(line))
        else:
            lines.append(line)
    text = ''.join(lines)
    text = re.sub(r'<!--.*?-->', lambda m: blank(m.group()), text, flags=re.S)
    # Match equal-length backtick runs in linear time, including code that
    # contains shorter backtick runs. Unclosed runs remain literal prose.
    runs = []
    for match in re.finditer(r'`+', text):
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


def destinations(text: str):
    """Yield (line, destination, syntax) for actual prose link destinations."""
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
    for match in re.finditer(r'\b(?:href|src)\s*=\s*[\"\']([^\"\']+)[\"\']', text, re.I):
        hits.append((match.start(), html.unescape(match.group(1)), 'html'))
    for position, destination, kind in sorted(set(hits)):
        yield text.count('\n', 0, position) + 1, destination, kind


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
    command = ['git', '-C', str(root), 'ls-files', '--cached', '--others', '--exclude-standard', '-z', '--', '*.md', '*.markdown']
    result = subprocess.run(command, check=True, capture_output=True)
    paths = {root / name.decode('utf-8') for name in result.stdout.split(b'\0') if name}
    return sorted(path for path in paths if path.is_file())


def check(root: Path) -> dict:
    sources = markdown_files(root)
    errors, external, local = [], 0, 0
    anchors = {}
    for source in sources:
        source_name = source.relative_to(root).as_posix()
        text = source.read_text(encoding='utf-8')
        for line, url, kind in destinations(text):
            record = {'source': source_name, 'line': line, 'url': url, 'syntax': kind}
            try:
                parts = urlsplit(url)
            except ValueError as error:
                errors.append(dict(record, problem=f'malformed URL: {error}'))
                continue
            if parts.scheme or parts.netloc:
                external += 1
                continue
            local += 1
            target = re.sub(r'\\([ !"#$%&\'()*+,\-./:;<=>?@[\]^_`{|}~])', r'\1', unquote(parts.path))
            path = (root / target.lstrip('/')) if target.startswith('/') else (source.parent / target if target else source)
            path = Path(os.path.normpath(path))
            try:
                display_path = path.relative_to(root).as_posix()
            except ValueError:
                errors.append(dict(record, problem='path escapes repository'))
                continue
            if not path.exists():
                errors.append(dict(record, target=display_path, problem='missing path'))
                continue
            fragment = unquote(parts.fragment)
            if not fragment or not path.is_file():
                continue
            if re.fullmatch(r'L\d+(?:-L?\d+)?', fragment):
                line_numbers = [int(number) for number in re.findall(r'\d+', fragment)]
                if min(line_numbers) < 1 or max(line_numbers) > len(path.read_text(errors='replace').splitlines()):
                    errors.append(dict(record, target=display_path, problem='source line anchor out of range'))
                continue
            if path.suffix.lower() not in {'.md', '.markdown'}:
                continue
            if path not in anchors:
                anchors[path] = heading_anchors(path.read_text(encoding='utf-8'))
            if fragment not in anchors[path]:
                errors.append(dict(record, target=display_path, problem='missing Markdown heading/id'))
    return {'markdown_files': len(sources), 'local_links': local, 'external_links_not_network_checked': external, 'errors': errors}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--check', action='store_true', help='check links (the default)')
    parser.add_argument('--root', type=Path, default=Path(__file__).resolve().parent.parent, help=argparse.SUPPRESS)
    parser.add_argument('--json', type=Path, help='write the full check result as JSON')
    args = parser.parse_args()
    report = check(args.root.resolve())
    if args.json:
        args.json.write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    for error in report['errors']:
        print(f"{error['source']}:{error['line']}: {error['problem']}: {error['url']}")
    print(f"[references] {report['markdown_files']} Markdown files; {report['local_links']} local links; {len(report['errors'])} error(s); {report['external_links_not_network_checked']} external links not network-checked")
    return 1 if report['errors'] else 0


if __name__ == '__main__':
    sys.exit(main())
