"""Read-only binding of the accepted source/model to emitted CNF and mapping."""
from pathlib import Path
import hashlib
import json

HERE = Path(__file__).resolve().parent
SOURCE = Path('/tmp/4363-t240-producer/research/checkpoints/4363-w20-t240')
sha = lambda b: hashlib.sha256(b).hexdigest()

def main():
    raw = {n: (SOURCE / n).read_bytes() for n in
           ['cdcl_encoding.py', 'cdcl-model.json', 'sat-mapping.json', 'encoding-receipt.json',
            'encoding-controls.py', 'encoding-controls.json']}
    model = json.loads(raw['cdcl-model.json'])
    mapping = json.loads(raw['sat-mapping.json'])
    receipt = json.loads(raw['encoding-receipt.json'])
    controls = json.loads(raw['encoding-controls.json'])
    assert receipt['status'] == 'ENCODED_NOT_SOLVED'
    assert receipt['source_sha256'] == sha(raw['cdcl_encoding.py']) == '7c44158a4f3a10f1102f7820fee5d142f0cbc380acb78f76efa231cc81132488'
    assert receipt['model_sha256'] == sha(raw['cdcl-model.json']) == 'f0b0fc47bd175e05bc77130be7a16a37589130ca5060347cedc95d822cb14d58'
    assert receipt['mapping_sha256'] == sha(raw['sat-mapping.json'])
    assert mapping['model_metadata'] == model['metadata']
    assert len(mapping['bits']) == len(model['dom']) == 28096
    input_variables = set()
    singleton_count = 0
    for mask, bits in zip(model['dom'], mapping['bits']):
        values = [x for x in range(19) if mask >> x & 1]
        assert values
        width = max(1, max(values).bit_length())
        assert len(bits) == width
        if len(values) == 1:
            assert bits == [1 if values[0] >> i & 1 else -1 for i in range(width)]
            singleton_count += 1
        else:
            assert all(isinstance(v, int) and 1 < v <= receipt['variables'] for v in bits)
            assert len(set(bits)) == len(bits) and not input_variables.intersection(bits)
            input_variables.update(bits)
    cnf = SOURCE / 'remaining.cnf'
    h = hashlib.sha256()
    byte_count = line_count = 0
    first_lines = []
    with cnf.open('rb') as stream:
        for line in stream:
            h.update(line)
            byte_count += len(line)
            line_count += 1
            if line_count <= 2:
                first_lines.append(line.strip().decode())
    assert first_lines == [f"p cnf {receipt['variables']} {receipt['clauses']}", '1 0']
    assert line_count - 1 == receipt['clauses']
    assert byte_count == receipt['cnf_bytes'] and h.hexdigest() == receipt['cnf_sha256']
    assert controls['status'] == 'PASS' and controls['source_sha256'] == receipt['source_sha256']
    assert (controls['cases'], controls['sat'], controls['unsat']) == (36760, 312, 36448)
    extra = {(tuple(x['ids']), x['relation']): x for x in controls['models']}
    assert extra[((0, 0, 1), 'sum')]['sat'] == 10
    assert extra[((0, 1, 1), 'sum')]['sat'] == 10
    assert extra[((0, 0), 'w20_pair_functional_alias')]['sat'] == 1
    assert extra[((0, 0), 'w20_pair_alias')]['sat'] == 2
    assert all((SOURCE / name).read_bytes() == data for name, data in raw.items())
    result = {'status': 'PASS_STREAMED_ARTIFACT_IDENTITY_AND_MAPPING',
              'source_pins': {name: sha(data) for name, data in raw.items()},
              'cnf_sha256': h.hexdigest(), 'cnf_bytes': byte_count,
              'variables': receipt['variables'], 'clauses': receipt['clauses'],
              'true_literal_one_unit_present': True,
              'original_id_vectors': len(mapping['bits']), 'singleton_id_vectors': singleton_count,
              'distinct_nonconstant_input_bit_variables': len(input_variables),
              'final_owner_truth_table_cases': controls['cases'], 'final_owner_truth_table_pass': True,
              'own_solver_invocations': 0, 'own_encoder_instantiations': 0,
              'verification_scope': 'Source/artifact consistency and reviewed existing controls, not SAT/UNSAT or Lean certification',
              'script_sha256': sha(Path(__file__).read_bytes())}
    (HERE / 'STREAMED_ARTIFACT_REVIEW.json').write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps(result))

if __name__ == '__main__':
    main()
