# Repository maintenance

## Contributor statistics

The [saved contributor table](CONTRIBUTORS.md) is the exact original report through commit `2243e27cd9d8ec477c9c900cb7fc1a2daecdb008`. Its measurement cut, Git-author grouping, mixed per-commit metadata/local-Git counting, and resumable checkpoint remain unchanged. It is not a count for a later canonical tree.

The original [contributor tool](../../tools/contributor_stats.py) and [seven offline tests](../../tools/test_contributor_stats.py) are preserved byte-for-byte. The report documents incremental refresh using a dedicated bare Git cache; it does not require reactivating the retired bootstrap workflow.

```sh
python3 tools/contributor_stats.py --refresh --repo ../p196-stats.git --report table.md
python3 -m unittest discover -s tools -p 'test_contributor_stats.py' -v
```

The earlier [implementation](../history/maintenance/contributor-statistics/contributor_stats.previous.py.txt) and [retired metadata bootstrap](../history/maintenance/contributor-statistics/metadata-bootstrap.yml.txt) remain inert historical sources. The migration source packet asserts no execution of the seven tests. Current tool/test admission and final repository checks remain separate from preservation of this functionality.
