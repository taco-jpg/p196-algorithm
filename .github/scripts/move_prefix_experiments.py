"""Move the historical 196 prefix-abstraction experiments by mathematical topic."""

import csv
import hashlib
import json
import posixpath
import re
import subprocess
from pathlib import Path

ROOT = 'calculation/actual196-prefix-abstractions'
TOPICS = {
    'agent-01': 'forward-reachability',
    'agent-02': 'invariant-census',
    'agent-03': 'state-refinement',
    'agent-04': 'cycle-structure',
    'agent-05': 'delay-witnesses',
    'agent-19': 'verification/earlier-results',
    'agent-20': 'verification/prefix-exclusion-chain',
}
LEDGER = Path('docs/audit/preservation_changes.json')
TEXT = {'.md', '.rst', '.txt', '.py', '.sh', '.c', '.cpp', '.in', '.json',
        '.yml', '.yaml', '.tex', '.toml'}
GEN = {'docs/FILE_INDEX.md', 'docs/COMPUTATION_INDEX.md', 'docs/RESEARCH_INDEX.md',
       'docs/DRAFT_INDEX.md', 'docs/FORMALIZATION_BACKLOG.md', 'docs/ARCHIVE_CONTENTS.md'}
ARCHIVED = ('docs/audit/', 'docs/history/repository/', 'research/checkpoints/')
PATHS = re.compile(r'(?:\.\.?/)+(?:[A-Za-z0-9_+.-]+/)*[A-Za-z0-9_+.-]+/?')
SPRINT = re.compile(r'(?<![A-Za-z0-9_./-])sprint(?=/|[\x60\)\]\s])'
                    r'(?:/[A-Za-z0-9_.+-]+)*/?')
IMMUTABLE = re.compile(r'(?:(?:/blob/|/tree/)[0-9a-f]{7,40}/|'
                       r'\b[0-9a-f]{7,40}:|\b(?:snapshots|original)/)$')


def git(*args):
    return subprocess.check_output(['git', *args])


def destination(path):
    if path.rstrip('/') == 'sprint':
        return ROOT + ('/' if path.endswith('/') else '')
    if not path.startswith('sprint/'):
        return path
    parts = path.split('/')
    if parts[1] in TOPICS:
        return '/'.join((ROOT, TOPICS[parts[1]], *parts[2:]))
    return ROOT + path[len('sprint'):]


def under(root, path):
    return path == root or path.startswith(root + '/')


def rewrite(text, source, target):
    source_dir = posixpath.dirname(source) or '.'
    target_dir = posixpath.dirname(target) or '.'

    def resolve_relative(match):
        token = match.group()
        absolute = posixpath.normpath(posixpath.join(source_dir, token))
        if not under('sprint', absolute) and source_dir == target_dir:
            return token
        if absolute == '..' or absolute.startswith('../'):
            return token
        actual = destination(absolute)
        if actual == absolute and actual not in ALL_PATHS and actual not in ALL_DIRS:
            if not absolute.startswith(('lean/', 'calculation/', 'docs/')) and absolute != 'RESULTS.md':
                return token
        result = posixpath.relpath(actual, target_dir)
        if token.endswith('/'):
            result += '/'
        return result

    relocated_links = PATHS.sub(resolve_relative, text)

    def resolve_root(match):
        token = match.group()
        if token == 'sprint' or IMMUTABLE.search(relocated_links[max(0, match.start() - 70):match.start()]):
            return token
        return destination(token)

    changed = SPRINT.sub(resolve_root, relocated_links)
    if source.endswith(('/run_all.sh', '/run.sh')):
        changed = changed.replace('agent04-data', 'cycle-data')
    return changed


def update_catalog(path, new_body):
    if path == 'tools/research_catalog.py':
        needle = "    if parts[1] in ('new_structures', 'decimal_frontier', 'neutral_band'):"
        replacement = (
            f"    if parts[1] == '{ROOT.split('/')[1]}':\n"
            "        depth = 4 if parts[2] == 'verification' else 3\n"
            "        return '/'.join(parts[:min(depth, len(parts) if directory else len(parts)-1)])\n"
            + needle
        )
        if new_body.count(needle) != 1:
            raise ValueError('Catalog computation grouping changed concurrently')
        new_body = new_body.replace(needle, replacement)
        new_body = new_body.replace(
            rf'| `{ROOT}/` | Preserved sprint research with its original relative paths. |\n',
            '',
        )
    return new_body


def update_preservation(moves, changed):
    ledger = json.loads(LEDGER.read_text())
    mappings = ledger['path_mappings']
    approved = {row['path']: row for row in ledger['changes']}
    with Path('docs/audit/original-tree.tsv').open(newline='') as stream:
        for source in csv.DictReader(stream, delimiter='\t'):
            original = source['original_path']
            current = original
            for mapping in mappings:
                before = mapping['original_prefix']
                if original.startswith(before):
                    current = mapping['current_prefix'] + original[len(before):]
                    break
            if current not in moves and current not in changed:
                continue
            target = moves.get(current, current)
            if original in approved and target != current:
                approved[original]['current_path'] = target
            if current in changed:
                receipt = approved.get(original, {})
                if receipt:
                    past = {key: value for key, value in receipt.items() if key != 'review_history'}
                    receipt.setdefault('review_history', []).append(past)
                receipt.update(path=original, current_path=target,
                               original_git_blob=source['git_blob_sha1'],
                               current_sha256=hashlib.sha256(Path(target).read_bytes()).hexdigest(),
                               reason='Update navigation or reproduction paths for the prefix-abstraction experiments.')
                approved[original] = receipt
    for old in ('sprint/README.md', *(f'sprint/{key}/' for key in TOPICS)):
        if any(old.startswith(row['original_prefix']) or row['original_prefix'].startswith(old) for row in mappings):
            raise ValueError(f'Conflicting preservation mapping for {old}')
        mappings.append({'original_prefix': old, 'current_prefix': destination(old),
                         'reason': 'Group prefix-abstraction experiments by mathematical subject.'})
    ledger['changes'] = sorted(approved.values(), key=lambda row: row['path'])
    LEDGER.write_text(json.dumps(ledger, indent=2, ensure_ascii=False) + '\n')


def update_index(path):
    links = [
        ('Forward reachability', 'forward-reachability', 'The width-eight strongly connected core.'),
        ('Invariant census', 'invariant-census', 'Forward-invariant exclusions through width nine.'),
        ('State refinement', 'state-refinement', 'Comparison of the refined and original forward states.'),
        ('Cycle structure', 'cycle-structure', 'Cycles and realized prefixes in the abstraction.'),
        ('Delay witnesses', 'delay-witnesses', 'Lower bounds for prefix certificates.'),
        ('Review of earlier results', 'verification/earlier-results', 'Checks on eleven earlier claims.'),
        ('Review of the prefix-exclusion chain', 'verification/prefix-exclusion-chain',
         'Assumptions and scope of the certificate implication.'),
    ]
    rows = '\n'.join(f'| [{name}]({directory}/REPORT.md) | {scope} |' for name, directory, scope in links)
    Path(path).write_text(f"""# Prefix abstractions for the orbit of 196

These experiments study finite abstractions of the decimal orbit of 196. The
reports distinguish observed behavior, finite exclusions, and registered Lean results.

| Topic | Scope |
| --- | --- |
{rows}

The [four-digit prefix census](../prefix4_status.csv) supersedes the tables in
the early reports. The [earlier research narrative](../../docs/history/research/legacy-results.md)
retains the original publication context. The [preservation record](../../docs/audit/preservation_changes.json)
maps the original paths to this layout. The restored [width-eight SCC log](forward-reachability/results/L8scc.log)
retains its original bytes.
""")


def main():
    global ALL_PATHS, ALL_DIRS
    records = git('ls-files', '-z').decode().split('\0')
    ALL_PATHS = set(records) - {''}
    ALL_DIRS = {parent.as_posix() for name in ALL_PATHS for parent in Path(name).parents}
    moves = {source: destination(source) for source in ALL_PATHS if source.startswith('sprint/')}
    if len(moves) < 100 or set(moves.values()) & ALL_PATHS:
        raise ValueError('Unexpected experiment paths or destination collision')
    embedded = set(p.split('/')[1] for p in moves)
    if embedded != set(TOPICS) | {'README.md'}:
        raise ValueError('Unclassified experiment family')
    changed = {}
    for source in sorted(ALL_PATHS):
        target = moves.get(source, source)
        file = Path(source)
        if target != source:
            Path(target).parent.mkdir(parents=True, exist_ok=True)
            file.rename(target)
        if (file.suffix not in TEXT or Path(target).is_symlink() or source in GEN
                or source.startswith(('docs/catalog/', *ARCHIVED)) or source == 'docs/REFERENCE_DISPOSITIONS.json'):
            continue
        if target == source and file.suffix == '.txt':
            continue
        raw = Path(target).read_bytes()
        if source == target and b'sprint/' not in raw and b'/sprint' not in raw:
            continue
        try:
            content = raw.decode('utf-8')
        except UnicodeDecodeError:
            continue
        result = update_catalog(source, rewrite(content, source, target))
        if content != result:
            Path(target).write_bytes(result.encode('utf-8'))
            changed[source] = target
    update_index(moves['sprint/README.md'])
    changed['sprint/README.md'] = moves['sprint/README.md']
    for target in moves.values():
        with Path(target).open('rb') as stream:
            if not stream.read(4).startswith(b'#!'):
                continue
        if target.endswith('.sh'):
            subprocess.run(['bash', '-n', target], check=True)
    update_preservation(moves, changed)
    git('add', '-A')
    indexed = set(git('ls-files', '-z').decode().split('\0'))
    if set(moves) & indexed or set(moves.values()) - indexed:
        raise ValueError('Experiment path migration did not match the staged tree')
    git('diff', '--cached', '--check')
    print(f'Moved {len(moves)} files. Updated {len(changed)} text files.')


if __name__ == '__main__':
    main()
