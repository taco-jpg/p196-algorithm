import base64, gzip, hashlib, json, pathlib, re, shutil

here = pathlib.Path(__file__).resolve().parent
root = here / 'packet'
root.mkdir(exist_ok=False)

def fp(b):
    if isinstance(b, str): b = b.encode()
    return {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(),
            'git_blob_sha1': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest(), 'mode': '100644'}

def put(path, value):
    p = root / path
    p.parent.mkdir(parents=True, exist_ok=True)
    if isinstance(value, dict) or isinstance(value, list):
        value = json.dumps(value, indent=2, ensure_ascii=False) + '\n'
    p.write_bytes(value.encode() if isinstance(value, str) else value)

def copy(path, destination=None):
    put(destination or path.name, path.read_bytes())

for p in sorted(here.iterdir()):
    if p.is_file() and p.suffix != '.olean' and p.name not in ['prepare_packet.py']:
        copy(p)
copy(pathlib.Path(__file__))
old = pathlib.Path('/workspace/scratch/cap-normal-sixteen-exit-0001')
for p in sorted(old.iterdir()):
    if p.is_file(): copy(p, 'history/attempt1/' + p.name)
for p in sorted((here / 'references').iterdir()): copy(p, 'references/' + p.name)
normal = pathlib.Path('/workspace/scratch/root64-normal-matched-one-successor/NormalMatchedOneSuccessor.lean')
copy(normal, 'references/NormalMatchedOneSuccessor.lean')
normal_review = pathlib.Path('/workspace/scratch/cap_normal_matched_one_review_0001/publication/INDEPENDENT_COMPONENT_REVIEW.json')
normal_readback = pathlib.Path('/workspace/scratch/cap_normal_matched_one_review_0001/readback/SOURCE_READBACK.json')
copy(normal_review, 'references/NORMAL_GENUINE_REVIEW.json')
copy(normal_readback, 'references/NORMAL_GENUINE_READBACK.json')
source = (here / 'NormalSixteenExit.lean').read_text()
prior = normal.read_text()
copies = []
for name in ['row_bit', 'row_high', 'row_low', 'row_ng', 'row_grow']:
    match = re.search(r'^private theorem ' + name + r'\b[\s\S]*?(?=\n(?:private theorem|theorem|def) )', source, re.M)
    assert match
    text = match.group(0).rstrip() + '\n'
    assert source.count(text) == prior.count(text) == 1
    copies.append({'name': name, 'text': text, 'fingerprint': fp(text)})
put('EXACT_PRIVATE_COPIES.json', {'schema': 1, 'source_commit': '836b50282a8b05b9baa9a181e468f2d2fd972d6a',
    'source_file': 'NormalMatchedOneSuccessor.lean', 'copies': copies})
object_bytes = (here / 'NormalSixteenExit.olean').read_bytes()
compressed = gzip.compress(object_bytes, compresslevel=9, mtime=0)
parts = []
for i, offset in enumerate(range(0, len(compressed), 300000)):
    chunk = compressed[offset:offset + 300000]
    encoded = base64.b64encode(chunk) + b'\n'
    path = f'object_segments/part-{i:04d}.txt'
    put(path, encoded)
    parts.append({'index': i, 'path': path, 'offset': offset, 'encoded': fp(encoded), 'decoded': fp(chunk)})
put('OBJECT_ENCODING.json', {'schema': 1, 'format': 'ordered-base64-chunks-of-one-gzip-member',
    'decode_order': 'Strict base64-decode each ordered part, concatenate gzip chunks, then decompress exactly once.',
    'parts': parts, 'gzip': fp(compressed), 'object': fp(object_bytes), 'object_basename': 'NormalSixteenExit.olean'})
verification = json.loads((here / 'LEAN_VERIFICATION.json').read_text())
put('DEPENDENCY_PROVENANCE.json', {'schema': 1,
    'boundary': {'commit': '0a5c5084452cc91d94731060c3d1725aa0263a81',
        'root': 'research/checkpoints/f86-uniform-one-boundary-and-actual-u29',
        'readback_commit': '0d6d4c5925ae31397c2b2495b869447cd1462377',
        'source': fp((root / 'references/UniformOneBoundary.lean').read_bytes()),
        'saved_verification': fp((root / 'references/BOUNDARY_LEAN_VERIFICATION.json').read_bytes()),
        'saved_readback': fp((root / 'references/BOUNDARY_PUBLICATION_READBACK.json').read_bytes()),
        'qualification': 'Root-authored dependency has saved compile/replay/literal-audit success. No separate independent boundary approval is claimed here.'},
    'normal': {'commit': '836b50282a8b05b9baa9a181e468f2d2fd972d6a',
        'root': 'research/checkpoints/f86-general-normal-matched-one-successor',
        'source': fp(prior),
        'review_commit': 'b6e4a0a78f702c2a52090e49d4c1c19a6cb8b2e7',
        'review_root': 'research/checkpoints/f86-general-normal-matched-one-independent-review',
        'review_main': fp(normal_review.read_bytes()),
        'readback_commit': '9c6f0b5107fd876ae1cbd0221da6ce4ae387b611',
        'readback_root': 'research/checkpoints/f86-general-normal-matched-one-independent-readback',
        'review_readback': fp(normal_readback.read_bytes())},
    'object_inputs': {'count': 24, 'complete_pins': 'INPUT_OBJECT_BINDINGS.json',
        'complete_before_and_post_stage_bindings': 'LEAN_VERIFICATION.json'},
    'dependency_stage_reruns': 0})
put('COMPONENT_REPORT.json', {'schema': 1, 'status': 'CHECKED_COMPONENT_FULL_ORIGINAL_ENDPOINT_UNCOMPILED',
    'source': verification['source'], 'audit': verification['audit'], 'object': verification['object'],
    'public_interfaces': {'same_normal_sixteen_exit': 39, 'same_u26_nine_one_nine_forces_twelve': 51},
    'original_interface': {'retained_arguments': 49, 'added_hypotheses': ['U 28 = 1', 'U 29 = 9'], 'added_width_assumptions': 0},
    'rows': [[8, 17, 0, 0], [8, 18, 0, 1], [9, 9, 1, 0]],
    'row_columns': ['R next', 'Q next', 'reflected T carry at following cut', 'reflected R carry at following cut'],
    'actual_consequence': ['P 25 = 11', '31 <= V', '33 <= L', 'U 30 = 12', 'P 30 = 2', 'A 30 = 9'],
    'same_witnesses': ['A', 'P', 'U', 'V', 'W', 'L'],
    'new_private_proofs': ['sixteen_next_scalar', 'sixteen_ancestor_scalar'],
    'exact_private_copies': 5, 'new_public_theorems': 2,
    'actual_stage_seconds': [s['seconds'] for s in verification['stages']],
    'failed_first_attempt': {'directory': 'history/attempt1', 'compile_seconds': 6.0154506969993236,
        'cause': 'Unused hQi warning and unnormalized carry-index arithmetic in ph29.', 'object': None,
        'exact_correction': 'EXACT_ATTEMPT2_REPAIR.json'},
    'lower_mismatch_qualification': 'The Q30=9 survivor has low Q carry 1, and is not asserted to satisfy a low-Q-zero frame.',
    'full_original196_endpoint_compiled': False, 'accepted_pool_change': 0, 'P196': 'UNDECIDED',
    'new_provider_requests': 0, 'branch_or_ref_mutations': 0, 'historical_stage_reruns': 0,
    'independent_review': None})
put('README.md', '''# Normal Q16 exit with the same ancestors

This packet contains two checked Lean component theorems and an expanded literal imported audit. The generic theorem derives the lower wrap from the existing matched ancestor at a normal Q16 exit. The actual-history theorem retains the original 49-argument entry interface and adds only U28=1 and U29=9. It forces P25=11, V>=31, L>=33, U30=12, P30=2, A30=9 and the three correlated R/Q/carry alternatives recorded in COMPONENT_REPORT.json.

The second source passed compilation, official replay and the complete literal audit under the same strict 60-second, 8-GiB, one-CPU, 64-MiB-stack limits. All 24 dependency objects remained exact. The failed first source, compiler output and exact two-part correction are retained. No failed or accepted old stage was rerun. The current object is preserved through the complete ordered gzip/base64 carrier.

This is component acceptance only. It does not compile the full original196 consumer, alter the accepted pool or establish realizability. The Q30=9 alternative is not a low-Q-zero frame. No current independent review or provider/native workflow action is claimed.

The bounded DATA checker consumes this packet and writes a new report; it does not execute Lean or a provider. Its command is in AUTHOR_DATA_INPUT_RECIPE.json.
''')
checker_inputs = sorted(p.relative_to(root).as_posix() for p in root.rglob('*') if p.is_file())
put('AUTHOR_DATA_INPUT_RECIPE.json', {'schema': 1, 'entrypoint': 'CHECK_COMPONENT_DATA.py',
    'command': ['python3', 'CHECK_COMPONENT_DATA.py', 'PACKET_DIRECTORY', 'NEW_REPORT_PATH'],
    'input_paths': checker_inputs, 'input_count': len(checker_inputs),
    'mode': 'Pure saved DATA; no Lean, provider, native workflow, decoder or old suite execution.'})
print(json.dumps({'packet': str(root), 'current_files': len(list(root.rglob('*'))),
    'object_gzip_bytes': len(compressed), 'object_parts': len(parts)}))
