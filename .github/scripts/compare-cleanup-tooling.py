import json
from pathlib import Path
import sys
import unittest


class CapturedResult(unittest.TestResult):
    def __init__(self):
        super().__init__()
        self.outcomes = []

    def key(self, test):
        return test.id()

    def addError(self, test, err):
        super().addError(test, err)
        self.outcomes.append((self.key(test), 'error', err[0].__name__))

    def addFailure(self, test, err):
        super().addFailure(test, err)
        self.outcomes.append((self.key(test), 'failure', err[0].__name__))

    def addSubTest(self, test, subtest, error):
        super().addSubTest(test, subtest, error)
        if error:
            label = 'failure' if issubclass(error[0], test.failureException) else 'error'
            self.outcomes.append((subtest.id(), label, error[0].__name__))


result = CapturedResult()
suite = unittest.defaultTestLoader.discover('tools', pattern='test_*.py')
suite.run(result)
document = {'tests':result.testsRun, 'failed': sorted(result.outcomes),
            'skipped': sorted(test.id() for test, _ in result.skipped)}
destination = Path(sys.argv[1])
destination.write_text(json.dumps(document, indent=2, sort_keys=True)+'\n')
print(f"{document['tests']} tests, {len(document['failed'])} failure or error records")
for row in document['failed']:
    print(*row, sep=' | ')
if len(sys.argv) > 2:
    baseline = json.loads(Path(sys.argv[2]).read_text())
    def records(items):
        return {tuple(row) for row in items}
    new = records(document['failed']) - records(baseline['failed'])
    skipped = set(document['skipped']) - set(baseline['skipped'])
    assert not new and not skipped and document['tests'] >= baseline['tests'], (new, skipped)
    if baseline['failed']:
        print(f"Baseline verification had {len(baseline['failed'])} failing records. No new failures or skips in this batch.")
