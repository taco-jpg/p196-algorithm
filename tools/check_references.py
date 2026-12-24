#!/usr/bin/env python3
"""Check Markdown links against the current repository, without network access.

Usage: python3 tools/check_references.py --check
       python3 tools/check_references.py --json /tmp/reference-audit.json

Checks tracked and untracked (not ignored) Markdown and static HTML, including generated indexes.
Fenced/indented code, inline code and TeX math are excluded. Relative Markdown
links, reference definitions and HTML href/src attributes are checked. Markdown
heading fragments use GitHub-style slugs; explicit HTML ids and source line
anchors are accepted. Bare external URLs are inventoried but not asserted reachable.
Live-main links to this GitHub repository are checked locally; immutable historical
URLs remain provenance. Literal paths are audited separately, allowing both root-
relative and source-relative reproduction paths. Historical paths written as code
are not treated as clickable local links. Script-generated URLs and full Markdown
renderer behavior require separate review.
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


def prose_only(text: str, preserve_inline: bool = False) -> str:
    """Preserve line numbers while excluding non-prose Markdown regions."""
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
            if key in ('href', 'src'): self.links.append((self.getpos()[0], value, 'html-' + key))
            if key == 'id' or tag == 'a' and key == 'name': self.anchors.add(value)

    handle_startendtag = handle_starttag


def html_references(text):
    parser = HTMLReferences()
    parser.feed(text)
    return parser


def bare_urls(text):
    for number, line in enumerate(text.splitlines(), 1):
        for match in re.finditer(r'https?://[^\s<>"\'`]+', line):
            url = match.group().rstrip('.,;')
            for closing, opening in ((')', '('), (']', '['), ('}', '{')):
                while url.endswith(closing) and url.count(closing) > url.count(opening): url = url[:-1]
            if url: yield number, url, 'bare-url'


def destinations(text: str):
    """Yield (line, destination, syntax) for actual prose link destinations."""
    url_prose = prose_only(text, preserve_inline=True)
    text = prose_only(text)
    hits = []
    inline_link_spans = []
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
            inline_link_spans.append((match.start(), index))
    found = {}
    for position, destination, kind in sorted(set(hits)):
        number = text.count('\n', 0, position) + 1
        found[number, destination] = (number, destination, kind)
    for record in html_references(text).links:
        found.setdefault(record[:2], record)
    # Actual inline destinations were parsed above. Mask their complete syntax
    # before the bare-URL pass so a following colon or Markdown emphasis cannot
    # create a second, malformed destination such as "paper):" or "issue).**".
    # Blanking keeps source line numbers and genuine bare/code URLs unchanged.
    for start, end in inline_link_spans:
        url_prose = url_prose[:start] + blank(url_prose[start:end]) + url_prose[end:]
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
            if re.match(r'^(?:\./)?(?:lean|reports|results|calculation|sprint|tools|docs|chain_hunt_[^/ ]+)/', path):
                if not any(char in path for char in (' ', '<', '>', '*', '{', '}', '|', ';', '=', '$')):
                    yield number, path


def check(root: Path, progress: bool = False) -> dict:
    sources = markdown_files(root)
    with ThreadPoolExecutor(max_workers=16) as pool:
        document_texts = dict(zip(sources, pool.map(lambda p: p.read_text(encoding='utf-8'), sources)))
    errors, external, local = [], [], 0
    unresolved_literals, resolved_literals = [], 0
    anchors, exists = {}, {}
    def present(path):
        if path not in exists: exists[path] = path.exists()
        return exists[path]
    for index, source in enumerate(sources):
        if progress and index % 250 == 0:
            print(f'[references] checking {index}/{len(sources)} documents', flush=True)
        source_name = source.relative_to(root).as_posix()
        text = document_texts[source]
        references = html_references(text).links if source.suffix.lower() in ('.html', '.htm') else destinations(text)
        for line, url, kind in references:
            record = {'source': source_name, 'line': line, 'url': url, 'syntax': kind}
            try:
                parts = urlsplit(url)
            except ValueError as error:
                errors.append(dict(record, problem=f'malformed URL: {error}'))
                continue
            live_repo_path = None
            if parts.netloc.lower() in ('github.com', 'www.github.com'):
                match = re.match(r'^/taco-jpg/p196-algorithm/(?:blob|tree)/(?:main|HEAD)/(.*)$', parts.path)
                if match: live_repo_path = match.group(1)
            elif parts.netloc.lower() == 'raw.githubusercontent.com':
                match = re.match(r'^/taco-jpg/p196-algorithm/(?:main|HEAD)/(.*)$', parts.path)
                if match: live_repo_path = match.group(1)
            if parts.scheme == 'file':
                errors.append(dict(record, problem='nonportable file URI'))
                continue
            if (parts.scheme or parts.netloc) and live_repo_path is None:
                external.append(record)
                continue
            local += 1
            target = re.sub(r'\\([ !"#$%&\'()*+,\-./:;<=>?@[\]^_`{|}~])', r'\1', unquote(parts.path))
            path = root / unquote(live_repo_path) if live_repo_path is not None else ((root / target.lstrip('/')) if target.startswith('/') else (source.parent / target if target else source))
            path = Path(os.path.normpath(path))
            try:
                display_path = path.relative_to(root).as_posix()
            except ValueError:
                errors.append(dict(record, problem='path escapes repository'))
                continue
            if not present(path):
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
            if path.suffix.lower() not in {'.md', '.markdown', '.html', '.htm'}:
                continue
            if path not in anchors:
                target_text = document_texts[path] if path in document_texts else path.read_text(encoding='utf-8')
                anchors[path] = html_references(target_text).anchors if path.suffix.lower() in ('.html', '.htm') else heading_anchors(target_text)
            if fragment not in anchors[path]:
                errors.append(dict(record, target=display_path, problem='missing document heading/id'))
        if source.suffix.lower() not in ('.html', '.htm'):
            for line, literal in literal_paths(text):
                candidates = [root / literal, source.parent / literal]
                if any(present(path) for path in candidates): resolved_literals += 1
                else:
                    unresolved_literals.append({'source': source_name, 'line': line, 'path': literal,
                                                'classification': 'unresolved literal provenance; not a live navigation link'})
    return {'markdown_files': sum(p.suffix.lower() in ('.md', '.markdown') for p in sources),
            'html_files': sum(p.suffix.lower() in ('.html', '.htm') for p in sources),
            'local_links': local, 'external_links_not_network_checked': len(external), 'external_urls': external,
            'resolved_literal_paths': resolved_literals, 'unresolved_literal_paths': unresolved_literals, 'errors': errors,
            'limitations': ['No network reachability assertion.', 'Script-generated URLs and destinations are outside static parsing.',
                            'Unresolved literal historical paths require provenance review, not automatic deletion.',
                            'Heading rules model common GitHub Markdown; this is not a complete Markdown renderer.']}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--check', action='store_true', help='check links (the default)')
    parser.add_argument('--root', type=Path, default=Path(__file__).resolve().parent.parent, help=argparse.SUPPRESS)
    parser.add_argument('--json', type=Path, help='write the full check result as JSON')
    args = parser.parse_args()
    report = check(args.root.resolve(), progress=True)
    if args.json:
        args.json.write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    for error in report['errors']:
        print(f"{error['source']}:{error['line']}: {error['problem']}: {error['url']}")
    print(f"[references] {report['markdown_files']} Markdown and {report['html_files']} HTML files; {report['local_links']} local links; {len(report['errors'])} error(s); {report['external_links_not_network_checked']} external links not network-checked; {len(report['unresolved_literal_paths'])} unresolved literal provenance references")
    return 1 if report['errors'] else 0


if __name__ == '__main__':
    sys.exit(main())
