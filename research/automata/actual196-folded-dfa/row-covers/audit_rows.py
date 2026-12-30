"""Rebuild the row-family formulas and check the saved arithmetic evidence."""
import argparse
import json
from pathlib import Path

import congruence_cover
from lazy_rows import RowFamilies, add_known, fingerprint


def extract_observations(cover, extra, counts, tags):
    assert len(counts)==len(cover.base)
    assert sum(counts)<=sum(cover.minima)+extra
    assert all(type(n) is int and lo<=n<=hi
               for n,lo,hi in zip(counts,cover.minima,cover.widths,strict=True))
    assert len(tags)==len(cover.prefix) and tags[0]==0
    tags_by_word = dict(zip(cover.prefix, tags, strict=True))
    observations = {}
    for word, (q, _) in cover.prefix.items():
        assert type(tags_by_word[word]) is int and 0<=tags_by_word[word]<counts[q]
        if not word:
            continue
        base_source, _ = cover.prefix[word[:-1]]
        key = base_source, ord(word[-1])-ord('a'), tags_by_word[word[:-1]]
        old = observations.setdefault(key, (word,tags_by_word[word]))
        assert old[1]==tags_by_word[word]
    return observations


def restore(args):
    cover, actual, known, canonical, parse_paths, arithmetic = congruence_cover.setup(args)
    assert congruence_cover.replay_conflicts(cover,args.prefix_events)==112
    assert len(cover.base)==49 and sum(cover.minima)==62 and args.extra==4
    assert len(cover.cuts)==2205
    add_known(args.known, known, canonical)
    import letter_cover
    from audit_budget import verify_proof
    families = RowFamilies(cover)
    root = Path(args.archive)
    trial = json.loads((root/'trial.json').read_text())
    events = (root/'events.jsonl').read_text().splitlines()
    candidates = paths = 0
    for index, line in enumerate(events):
        event = json.loads(line)
        for key, expected in fingerprint(cover,index).items():
            assert event[key]==expected
        status = event['status']
        if status!='MODEL':
            assert index==len(events)-1 and status==trial['stop']
            if status=='UNSAT':
                verify_proof(root,Path(args.work),'rows-66',cover.dimacs(),
                             trial['proof_sha256'],args)
            continue
        if 'activate' in event:
            assert 1<=len(event['activate'])<=trial['batch']
            for q,letter in event['activate']:
                families.activate((q,letter))
            continue
        assert event['completion']=='NATIVE'
        path = root/f'{index:03}.json'
        model = json.loads(path.read_text())
        observations = extract_observations(cover,args.extra,model['counts'],model['tags'])
        assert type(model['variant']) is int and 0<=model['variant']<151
        for variant in range(model['variant']+1):
            table = cover.complete(observations,model['counts'],variant,canonical)
            if variant<model['variant']:
                assert table in known
        assert table==tuple(map(tuple,model['transition'])) and table not in known
        known.add(table)
        report = path.with_suffix('.quotient').read_text()
        if args.native:
            assert letter_cover.check_native(args.native,table)==report
        assert report.splitlines()[0].endswith('complete 1')
        learned = 0
        for time_index, words in parse_paths(report):
            letter_cover.verify_path(table,actual,time_index,words,arithmetic)
            learned += cover.exclude_path(time_index,words,actual)
            paths += 1
        assert learned
        candidates += 1
        families.sync()
    if event['status']=='MODEL':
        assert trial['stop']=='ROUND_LIMIT'
    assert candidates==len(list(root.glob('*.json')))-1
    assert candidates==trial['models'] and paths==trial['paths']
    final_digest = fingerprint(cover,len(events))['cnf']
    assert final_digest==trial['final_cnf'], final_digest
    return cover, actual, known, canonical, parse_paths, arithmetic, families, events, trial


def audit(args):
    _,_,_,_,_,_,families,events,trial = restore(args)
    print('PASS:',len(events),'rounds;',len(families.rows),'row families;',
          trial['models'],'new models;',trial['paths'],'arithmetic paths;',trial['stop'],flush=True)


if __name__=='__main__':
    p = argparse.ArgumentParser()
    congruence_cover.common(p)
    p.add_argument('prefix_events')
    p.add_argument('archive')
    p.add_argument('work')
    p.add_argument('history',nargs='+')
    p.add_argument('--known',nargs='+',required=True)
    p.add_argument('--native')
    p.add_argument('--lean')
    audit(p.parse_args())
