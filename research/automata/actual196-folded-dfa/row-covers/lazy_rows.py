"""Learn a whole row family when observed prefixes violate determinism."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import shutil
from types import SimpleNamespace
import time

import congruence_cover


class RowFamilies:
    def __init__(self, cover):
        self.cover = cover
        self.rows = {}
        self.bound = set()

    def key(self, word):
        q, _ = self.cover.prefix[word[:-1]]
        return q, ord(word[-1])-ord('a')

    def activate(self, key):
        cover = self.cover
        q, letter = key
        target = cover.base[q][letter]
        assert key not in self.rows
        assert any(self.key(w) == key for w in cover.prefix if w)
        self.rows[key] = [cover.active_slots(target) for _ in range(cover.widths[q])]
        self.sync()

    def sync(self):
        cover = self.cover
        for word, (_, after) in cover.prefix.items():
            if not word or word in self.bound:
                continue
            rows = self.rows.get(self.key(word))
            if rows is None:
                continue
            _, before = cover.prefix[word[:-1]]
            for flag, row in zip(before, rows, strict=True):
                for choice, result in zip(row, after, strict=True):
                    cover.add(-flag, -choice, result)
            self.bound.add(word)


def add_known(folders, known, canonical):
    for folder in folders:
        for path in Path(folder).glob('*.json'):
            known.add(canonical(json.loads(path.read_text())['transition'])[0])


def wait_for_tables(log, folder):
    while True:
        lines = Path(log).read_text().splitlines() if Path(log).is_file() else []
        if lines and lines[-1].split()[-1] in {'UNSAT', 'UNKNOWN', 'PROCESS_FAILURE', 'ROUND_LIMIT'}:
            return folder
        if lines and lines[-1] in {'EXACT_COMPLETION', 'INCOMPLETE'}:
            raise RuntimeError('A preceding search has a candidate requiring verification')
        time.sleep(1)


def fingerprint(cover, index):
    return dict(round=index, variables=cover.n, clauses=len(cover.cnf),
                cnf=hashlib.sha256(cover.dimacs()).hexdigest())


def search(args):
    out = Path(args.output)
    out.mkdir(parents=True, exist_ok=False)
    pending = args.wait_for
    replay = []
    if args.resume_from:
        from audit_rows import restore
        options = SimpleNamespace(**vars(args), archive=args.resume_from,
                                  work=args.output, lean=None)
        cover, actual, known, canonical, parse_paths, arithmetic, families, replay, previous = restore(options)
        if previous['stop']=='UNSAT':
            raise ValueError('The recorded budget is exhausted')
        if json.loads(replay[-1])['status']!='MODEL':
            replay = replay[:-1]
        for path in Path(args.resume_from).iterdir():
            if path.stem.isdecimal() and path.suffix in {'.quotient', '.json'}:
                shutil.copyfile(path, out/path.name)
    else:
        cover, actual, known, canonical, parse_paths, arithmetic = congruence_cover.setup(args)
        congruence_cover.replay_conflicts(cover, args.prefix_events)
        add_known(args.known, known, canonical)
        families = RowFamilies(cover)
    import letter_cover
    print('inherited cuts', len(cover.cuts), 'pair congruences', len(cover.congruences), flush=True)
    with (out/'events.jsonl').open('w', buffering=1) as archive:
        for event_line in replay:
            archive.write(event_line+'\n')
        for index in range(len(replay), len(replay)+args.rounds):
            event = fingerprint(cover, index)
            cnf = out/'next.cnf'
            cnf.write_bytes(cover.dimacs())
            job = subprocess.run([args.cadical, '-q', '-t', str(args.seconds),
                                  '--seed='+str(args.seed+index), str(cnf)],
                                 capture_output=True, text=True)
            event['status'] = {0:'UNKNOWN', 10:'MODEL', 20:'UNSAT'}.get(job.returncode, 'PROCESS_FAILURE')
            print(json.dumps(event), flush=True)
            if event['status'] != 'MODEL':
                archive.write(json.dumps(event)+'\n')
                return
            selected = {int(word) for line in job.stdout.splitlines() if line.startswith('v ')
                        for word in line[2:].split() if int(word)>0}
            conflicts, observations, counts, tags = cover.inspect(selected, len(cover.prefix))
            if conflicts:
                keys = list(dict.fromkeys(families.key(left) for left, _ in conflicts))[:args.batch]
                for key in keys:
                    families.activate(key)
                event['activate'] = keys
                print('activated families', len(keys), 'bound prefixes', len(families.bound), flush=True)
            else:
                if pending:
                    add_known([wait_for_tables(*pending)], known, canonical)
                    pending = None
                for variant in range(151):
                    table = cover.complete(observations, counts, variant, canonical)
                    if table not in known:
                        break
                else:
                    event['completion'] = 'PREVIOUS_TABLES'
                    archive.write(json.dumps(event)+'\n')
                    print('PREVIOUS_TABLES', flush=True)
                    return
                known.add(table)
                assert len(table) <= sum(cover.minima)+args.extra
                model = dict(transition=table, counts=counts, tags=list(tags.values()), variant=variant)
                stem = out/f'{index:03}'
                stem.with_suffix('.json').write_text(json.dumps(model, separators=(',',':'))+'\n')
                report = letter_cover.check_native(args.native, table)
                stem.with_suffix('.quotient').write_text(report)
                status = report.splitlines()[1]
                event['completion'] = status if status in {'INCOMPLETE', 'EXACT_COMPLETION'} else 'NATIVE'
                if event['completion'] != 'NATIVE':
                    archive.write(json.dumps(event)+'\n')
                    print(status, flush=True)
                    return
                assert report.splitlines()[0].endswith('complete 1')
                for time_index, path in parse_paths(report):
                    letter_cover.verify_path(table, actual, time_index, path, arithmetic)
                    cover.exclude_path(time_index, path, actual)
                families.sync()
                print('native table', len(table), 'states', len(report.splitlines())-1, 'paths', flush=True)
            archive.write(json.dumps(event)+'\n')
    print('ROUND_LIMIT', flush=True)


def parser():
    p = argparse.ArgumentParser()
    congruence_cover.common(p)
    p.add_argument('prefix_events')
    p.add_argument('native')
    p.add_argument('cadical')
    p.add_argument('output')
    p.add_argument('rounds', type=int)
    p.add_argument('seconds', type=int)
    p.add_argument('seed', type=int)
    p.add_argument('batch', type=int)
    p.add_argument('history', nargs='+')
    p.add_argument('--known', nargs='*', default=[])
    p.add_argument('--wait-for', nargs=2)
    p.add_argument('--resume-from')
    return p


if __name__ == '__main__':
    search(parser().parse_args())
