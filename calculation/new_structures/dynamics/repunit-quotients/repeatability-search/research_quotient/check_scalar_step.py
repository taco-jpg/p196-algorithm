"""Reconstruction of the recorded independent scalar-step validation."""
from pathlib import Path
import random
import subprocess

def main():
    rng = random.Random(19620261221)
    values = [1, 10, 109, 208, 10**30] + [
        rng.randrange(10**(n-1), 10**n)
        for n in range(1, 101) for _ in range(100)]
    executable = Path(__file__).with_name('expanding_cycles')
    run = subprocess.run([str(executable), '--step'],
        input='\n'.join(map(str, values))+'\n',
        text=True, capture_output=True, check=True)
    outputs = list(map(int, run.stdout.split()))
    if len(outputs) != len(values):
        raise RuntimeError('Incorrect output count')
    for x, actual in zip(values, outputs):
        expected = 10**len(str(x)) + x - int(str(x)[::-1])
        if actual != expected:
            raise RuntimeError((x, actual, expected))
    print(f'PASS: {len(values)} independent scalar-map checks')

if __name__ == '__main__':
    main()
