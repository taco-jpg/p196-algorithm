"""Lossless model storage and expanded working copies for continuation."""
import json
import lzma
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
TRIALS = ('trie-58','trie-typed','trie-two','trie-pair','sparse-49')


def unpack(work,trial):
    root = HERE/trial
    dest = work/trial
    dest.mkdir(exist_ok=True,parents=True)
    (dest/'models').mkdir(exist_ok=True)
    for key in ('config.json','domains.json'):
        (dest/key).write_bytes((root/key).read_bytes())
    count = json.loads((root/'config.json').read_text())['rounds']
    with lzma.open(root/'models.jsonl.xz','rt') as src:
        for i in range(count):
            data,report = json.loads(next(src))
            stem = dest/'models'/f'{i:03}'
            stem.with_suffix('.json').write_text(data)
            if report is not None:
                stem.with_suffix('.quotient').write_text(report)
        assert not src.read()


def pack(trial):
    root = HERE/trial
    count = json.loads((root/'config.json').read_text())['rounds']
    with lzma.open(root/'models.jsonl.xz','wt',preset=3) as out:
        for i in range(count):
            stem = root/'models'/f'{i:03}'
            data = stem.with_suffix('.json').read_text()
            report = None if json.loads(data).get('skip') else stem.with_suffix('.quotient').read_text()
            out.write(json.dumps([data,report],separators=(',',':'))+'\n')


if __name__=='__main__':
    for trial in TRIALS:
        if sys.argv[1]=='pack':
            pack(trial)
        else:
            unpack(Path(sys.argv[1]),trial)
