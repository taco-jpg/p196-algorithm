#!/usr/bin/env python3
"""Create the dedicated CI resource boundary; run under sudo on the hosted VM."""
import argparse
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import sys


def now():
    return datetime.now(timezone.utc).isoformat()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--path', type=Path, required=True)
    parser.add_argument('--uid', type=int, required=True)
    parser.add_argument('--gid', type=int, required=True)
    parser.add_argument('--receipt', type=Path, required=True)
    args = parser.parse_args()
    report = {'status': 'RUNNING', 'started_utc': now(), 'argv': sys.argv,
              'requested_path': str(args.path), 'mathematical_processes': 0}
    args.receipt.parent.mkdir(parents=True, exist_ok=True)

    def save():
        args.receipt.write_text(json.dumps(report, indent=2) + '\n')

    save()
    try:
        root = Path('/sys/fs/cgroup')
        if args.path.parent != root or not args.path.name.startswith('p196-r61-'):
            raise RuntimeError('Unexpected cgroup path')
        if os.geteuid() != 0:
            raise RuntimeError('Dedicated cgroup setup requires the hosted VM sudo step')
        available = set((root / 'cgroup.controllers').read_text().split())
        if not {'cpu', 'memory'} <= available:
            raise RuntimeError('cgroup v2 CPU and memory controllers unavailable')
        enabled = set((root / 'cgroup.subtree_control').read_text().split())
        missing = {'cpu', 'memory'} - enabled
        if missing:
            (root / 'cgroup.subtree_control').write_text(' '.join('+' + x for x in sorted(missing)))
        args.path.mkdir(exist_ok=False)
        settings = {'cpu.max': '100000 100000', 'memory.max': str(8 * 1024**3),
                    'memory.swap.max': '0', 'memory.oom.group': '1'}
        for name, value in settings.items():
            (args.path / name).write_text(value)
            if (args.path / name).read_text().strip() != value:
                raise RuntimeError('Resource setting failed: ' + name)
        os.chown(args.path / 'cgroup.procs', args.uid, args.gid)
        os.chmod(args.path / 'cgroup.procs', 0o600)
        report.update(status='PASS', settings={k: (args.path / k).read_text().strip() for k in settings},
                      delegated_uid=args.uid, delegated_gid=args.gid, exit_code=0)
        return 0
    except Exception as exc:
        report.update(status='FAIL', error=repr(exc), exit_code=1)
        return 1
    finally:
        report['finished_utc'] = now()
        save()


if __name__ == '__main__':
    raise SystemExit(main())
