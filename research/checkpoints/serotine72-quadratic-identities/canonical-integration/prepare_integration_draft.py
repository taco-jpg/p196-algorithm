#!/usr/bin/env python3
"""Prepare a fixed canonical patch; does not edit a checkout or run proof tools."""
from pathlib import Path
import difflib
import hashlib
import json
import shutil

HERE = Path(__file__).resolve().parent
WORK = HERE.parent
BASE = HERE / 'read_only_main'
DRAFT = HERE / 'draft_files'
ACCEPTED = WORK / 'accepted_universal_nine/packet'
BASE_COMMIT = '6c0bef5feb837984036478204a2d38249bfda93a'


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def git_blob(raw):
    return hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()


def json_write(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2) + '\n')


def main():
    guards = json.loads((BASE / 'INPUT_GUARDS.json').read_text())
    assert guards['base_commit'] == BASE_COMMIT and guards['reviewed_source_keys_absent']
    for item in guards['files']:
        assert git_blob((BASE / item['path']).read_bytes()) == item['git_blob'], item['path']
    acceptance = json.loads((ACCEPTED / 'ACCEPTANCE.json').read_text())
    new_audits = json.loads((ACCEPTED / 'new_theorem_audits_30.json').read_text())
    persistence = json.loads((WORK / 'accepted_universal_nine/PERSISTENCE.json').read_text())
    modules = ['P196.PaperQuadraticParity.CarryRuns', 'P196.PaperQuadraticParity.Identities']
    endpoints = [name for module in modules for name in new_audits[module]['axioms']]
    assert len(endpoints) == len(set(endpoints)) == 30
    patches, proposed = [], []

    def add_file(canonical, content, old=None):
        stored = canonical + '.txt' if canonical.endswith('.lean') else canonical
        path = DRAFT / stored
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(content)
        before = [] if old is None else old.decode().splitlines(keepends=True)
        patches.append(''.join(difflib.unified_diff(before, content.decode().splitlines(keepends=True),
            fromfile='/dev/null' if old is None else 'a/' + canonical, tofile='b/' + canonical)))
        proposed.append({'canonical_path': canonical, 'draft_path': str(path.relative_to(HERE)),
                         'sha256': sha(path), 'bytes': len(content),
                         'expected_old_git_blob': None if old is None else git_blob(old)})

    for module in modules:
        source = next(x for x in acceptance['modules'] if x['module'] == module)
        raw = (ACCEPTED / source['source_path']).read_bytes()
        assert hashlib.sha256(raw).hexdigest() == source['source_sha256']
        add_file('lean/' + module.replace('.', '/') + '.lean', raw)
    original = (BASE / 'lean/P196/PaperBulkLinearCharges/Congruence.lean.txt').read_bytes()
    repaired = (ACCEPTED / 'accepted_execution/gate/lean_env/P196/PaperBulkLinearCharges/Congruence.lean.txt').read_bytes()
    assert original.replace(b'  simpa using Int.dvd_zero M\n', b'  simp\n', 1) == repaired
    add_file('lean/P196/PaperBulkLinearCharges/Congruence.lean', repaired, original)
    registry = {'PaperQuadraticParity': {
        'id': 'Paper-Agent3-Quadratic-Parity-Universal-Nine',
        'title': 'Nine universal quadratic parity identities and exact cyclic carry-run equality',
        'scope': 'Formalizes the universal-identity component of reports/Agent3QuadraticParityNoGo.md. For arbitrary period48 coefficient and binary-carry functions satisfying the original ascending and descending CyclicCarry relations, exact integer telescoping proves equality of ascending and descending cyclic one-to-zero carry-run counts. In the original22-feature order (constant, six local bits, and fifteen distinct quadratic products), each of the nine literal masks [1,6,40,80,16640,33280,2162688,9240,1179672] has even feature sum. The proof uses actual cyclic carry recurrences and existing cyclic reindexing; it assumes no finite witness matrix or random-control result. This package covers these universal identities only. Gauge normalization, independence of the72 phase directions, the saved104 covariance certificate, physical finite-row correspondence and the complete no-nonzero-observable classification are separate obligations. It does not decide P196 or establish decimal Lychrel existence.',
        'roots': ['P196.PaperQuadraticParity.Identities'], 'modules': modules, 'endpoints': endpoints}}
    add_file('lean/registry.d/PaperQuadraticParity.json', (json.dumps(registry, indent=2) + '\n').encode())
    summary = {k: acceptance[k] for k in ['status', 'source_commit', 'workflow_run', 'modules', 'new_endpoint_count',
        'dependency_endpoint_count', 'original_recovered_imports', 'trace_file_count', 'limits', 'allowed_axioms', 'checker_binding', 'scope']}
    summary.update({'artifact': acceptance['artifact'],
        'compact_packet': {'path': 'research/checkpoints/serotine72-quadratic-identities/universal_nine_acceptance.tar.gz',
                           'bytes': persistence['archive_bytes'], 'sha256': persistence['archive_sha256']},
        'new_theorem_audits_30': new_audits,
        'canonical_integration_status': 'Historical isolated gate acceptance only; canonical integration and any composed/full-tree verification have separate receipts.'})
    add_file('docs/audit/serotine72_universal_nine_acceptance.json', (json.dumps(summary, indent=2) + '\n').encode())
    note = '''# Universal quadratic parity identities and cyclic carry runs

The two accepted modules prove the nine universal feature identities from the original quadratic-parity paper and its exact integer carry-run equality. The scope is period48 cyclic words with the original ascending and descending binary carry relations.

The carry theorem states that the sum of a_i(1-a_next(i)) equals the sum of d_i(1-d_next(i)) as integers. The feature theorems retain the paper's22-coordinate order and nine masks [1,6,40,80,16640,33280,2162688,9240,1179672]; each corresponding feature sum is even.

Actual strict compilation, official replay of the same objects and all30 imported public-endpoint audits passed in [run51661934169](https://github.com/taco-jpg/p196-algorithm/actions/runs/51661934169), source386e135305af59801db43915a8386758c6076c2c. The allowed axiom set is propext, Classical.choice and Quot.sound. Three original dependencies have36 separately recorded imported audits; four additional original dependencies are exact accepted source/object/trace transports. The [acceptance record](../docs/audit/serotine72_universal_nine_acceptance.json) and [compact exact evidence](../research/checkpoints/serotine72-quadratic-identities/universal_nine_acceptance.tar.gz) preserve those distinct scopes and the actual failed-source repair history.

Canonical modules are [CarryRuns](../lean/P196/PaperQuadraticParity/CarryRuns.lean) and [Identities](../lean/P196/PaperQuadraticParity/Identities.lean). The [registry fragment](../lean/registry.d/PaperQuadraticParity.json) lists all30 accepted endpoints. Existing Cong.refl receives only the reviewed strict-linter proof repair, replacing `simpa using Int.dvd_zero M` by `simp`; its statement is unchanged.

This result is partial coverage of [Agent3QuadraticParityNoGo](../reports/Agent3QuadraticParityNoGo.md). The saved104 dual-certificate assembly, normalized coefficient interfaces, physical covariance bindings and complete no-nonzero-observable conclusion remain outside this accepted gate. Neither this packet nor its integration draft resolves P196 or proves decimal Lychrel existence.
'''
    add_file('results/Agent3QuadraticParityUniversalIdentities.md', note.encode())
    coverage_path = BASE / 'reports/PaperProofCoverage.md'
    old_coverage = coverage_path.read_text()
    old_line = '| [Agent3QuadraticParityNoGo](../results/Agent3QuadraticParityNoGo.md) | **Unmapped**: no complete statement-level endpoint mapping asserted in this change. | None detected by exact-name search. |'
    new_line = '| [Agent3QuadraticParityNoGo](../results/Agent3QuadraticParityNoGo.md) | **Partial:** [PaperQuadraticParity](../lean/registry.d/PaperQuadraticParity.json) verifies the nine universal masks and exact cyclic carry-run equality. | Thirty imported endpoints passed the exact two-target gate; saved104 certificates, physical covariance binding and the full classification remain separate. |'
    assert old_coverage.count(old_line) == 1
    add_file('reports/PaperProofCoverage.md', old_coverage.replace(old_line, new_line).encode(), old_coverage.encode())
    curator = {}
    for path in ['reports/Agent3QuadraticParityNoGo.md', 'results/Agent3QuadraticParityNoGo.md',
                 'calculation/decimal_frontier/lattice_kinks/agent3_quadratic_parity/README.md']:
        curator[path] = {'disposition': 'mapped_subsets_review_remaining', 'packages': ['PaperQuadraticParity'],
            'registered_endpoints': endpoints,
            'remaining': ['Only the nine universal parity identities and exact carry-run equality are accepted in this gate.',
                'The saved104 dual certificate, gauge normalization and physical covariance correspondence are separate; the complete stated no-nonzero-observable theorem is not claimed here.',
                'The original2252-test census and randomized controls are historical computations, not rerun or independently accepted by this proof gate.'],
            'open_research': ['Finite-centre impossibility and the original decimal196 conjecture remain outside this result.'],
            'evidence': [path, 'lean/registry.d/PaperQuadraticParity.json', 'results/Agent3QuadraticParityUniversalIdentities.md',
                         'docs/audit/serotine72_universal_nine_acceptance.json'],
            'review_rationale': 'Exact partial correspondence to the original nine universal masks and integer carry-run argument; preserve the separate finite-rank and physical-binding obligations.',
            'reviewed_ref': BASE_COMMIT, 'source_sha256': sha(BASE / path),
            'verification_boundary': 'Actual acceptance is run51661934169 for two new modules and their named import closure. This is not one full execution of the final canonical repository.'}
    note_path = 'results/Agent3QuadraticParityUniversalIdentities.md'
    curator[note_path] = {
        'disposition': 'registered_scope_documented', 'packages': ['PaperQuadraticParity'],
        'registered_endpoints': endpoints,
        'remaining': ['The saved104 classification and global P196 conjecture are outside the exact registered scope.'],
        'open_research': [],
        'evidence': [note_path, 'lean/registry.d/PaperQuadraticParity.json', 'docs/audit/serotine72_universal_nine_acceptance.json'],
        'review_rationale': 'New scope note for exactly the accepted universal identities and carry-run equality.',
        'source_sha256': sha(DRAFT / note_path),
        'source_identity_scope': 'Exact new draft bytes; no historical source-ref is asserted for this not-yet-integrated note.',
        'verification_boundary': 'Actual run51661934169 supplies the isolated proof acceptance; no canonical full-tree execution is inferred.'}
    json_write(HERE / 'catalog_inputs_delta.json', {'schema': 1,
        'target': 'docs/catalog/coverage_annotations.json', 'expected_git_blob': guards['coverage_annotations_git_blob'],
        'operation': 'Add exactly these absent reviewed_sources keys; preserve every existing field and record.',
        'reviewed_sources_additions': curator})
    json_write(HERE / 'preservation_change.json', {'target': 'docs/audit/preservation_changes.json',
        'expected_git_blob': guards['preservation_changes_git_blob'], 'operation': 'Append one reviewed changes record; do not refresh unrelated hashes.',
        'change': {'path': 'lean/P196/PaperBulkLinearCharges/Congruence.lean',
                   'current_path': 'lean/P196/PaperBulkLinearCharges/Congruence.lean',
                   'original_git_blob': git_blob(original), 'original_sha256': hashlib.sha256(original).hexdigest(),
                   'current_sha256': hashlib.sha256(repaired).hexdigest(),
                   'reason': 'One proof-only strict-linter compatibility repair in Cong.refl: replace simpa using Int.dvd_zero M by simp after unfold Cong. All declarations, statements and imports are unchanged. Actual strict compile, SAME-object official replay and14 imported endpoint audits passed; run51661934169 retains that exact accepted object. Original source and actual failed compile log remain in the compact acceptance packet.'}})
    archive = WORK / 'accepted_universal_nine/universal_nine_acceptance.tar.gz'
    destination = DRAFT / 'research/checkpoints/serotine72-quadratic-identities/universal_nine_acceptance.tar.gz'
    destination.parent.mkdir(parents=True, exist_ok=True); shutil.copyfile(archive, destination)
    proposed.append({'canonical_path': str(destination.relative_to(DRAFT)), 'draft_path': str(destination.relative_to(HERE)),
                     'sha256': sha(destination), 'bytes': destination.stat().st_size, 'expected_old_git_blob': None})
    (HERE / 'canonical_source_integration.patch').write_text(''.join(patches))
    json_write(HERE / 'INTEGRATION_DRAFT.json', {'status': 'PREPARED_NOT_APPLIED', 'base_commit': BASE_COMMIT,
        'integration_owner': '28', 'files': proposed, 'patch_sha256': sha(HERE / 'canonical_source_integration.patch'),
        'catalog_delta_sha256': sha(HERE / 'catalog_inputs_delta.json'),
        'preservation_delta_sha256': sha(HERE / 'preservation_change.json'),
        'catalog_generation': 'Not run: this is a source-only draft outside the owner28 canonical checkout. Generated outputs must be regenerated through existing tools/research_catalog.py and staged using research_catalog.OUTPUTS; none is hand-edited.',
        'verification_boundary': 'Proof acceptance is the actual preserved isolated gate. No canonical full or changed-closure build is asserted.',
        'compiler_invocations': 0, 'checker_invocations': 0, 'remote_mutations': 0})
    print(json.dumps({'files': len(proposed), 'patch_sha256': sha(HERE / 'canonical_source_integration.patch'),
                     'draft_sha256': sha(HERE / 'INTEGRATION_DRAFT.json')}, indent=2))


if __name__ == '__main__':
    main()
