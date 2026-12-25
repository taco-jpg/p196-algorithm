from pathlib import Path
import ast,difflib,hashlib,json
T=Path('/workspace/library-files/.scratch-e8e69f9d0f3e-native/tooling/native10_publication_payload')
old=(T/'history/build_bound_payload.native9.003d.py').read_text();s=old;edits=[]
def edit(a,b,count=1):
 global s
 assert s.count(a)==count,(a[:100],s.count(a),count)
 s=s.replace(a,b);edits.append({'old':a,'new':b,'count':count})
def span(a,z,b):
 start=s.index(a);end=s.index(z,start);edit(s[start:end],b)
edit('native9','native10',s.count('native9'));edit('native8','native9',s.count('native8'))
edit('native-0009','native-0010',1)
edit('intake316','intake516',s.count('intake316'))
edit("BASE_PLAN = '38b23cc9d672a6ea2642dd2f80638ba2c255fe8afc99c771a60afb29f01c316d'","BASE_PLAN = 'f1e9cab9aca035a0861e67f520bbe3be38f31702f4680528a174776eb1551c8a'")
edit("BASE_WORKFLOW = '04519d1c1d3b431d63e9a1f581b11abfa89943086ba04b17bbd8a98d0640023d'","BASE_WORKFLOW = '980f8d4d4ab49ad59761d052c49e57fad47bcfcd940904586520ee09b349b7d3'")
edit("BASE_BUILDER = 'c2b2bb037eae75a4dd96232cf0ca59efbbcd6f58c4f61ff770e7e8f9d0c677e4'","BASE_BUILDER = '003d30216ffe3d653885f29c89acb54eeeb300aea918068326338027c2697431'")
edit("WRAPPER = '8ebb291a7ef9a0de3086229c1a259594d85f25fb87f043b0434538b379ef4d1c'","WRAPPER = '5386a08c54b46d5277356ed8945d4f3c54c1358276a672fde5918c104dd6a380'")
span("PARTS_HELPER = ","\ndef sha(p):",'''ORIGINAL_PARTS_HELPER = 'df72fb14888515d899234e757dcb1a96dd87b1e7fa0b4c616b9c34db22ffa2b6'
ASSEMBLER = '87ff37c8fd347728da9c5e016d2a528da7051775412d57c6e14351e577db1be0'
D2_PREPARER = 'fe805f9022cb85ab146b8ab37238440f2dc170a3acb36e407631d789935179a0'
D3_MANIFEST = '5b10fd1917153839f9f44d686a7995fc670e9247663dd39814066dfe1812be9c'
COVERAGE_SOURCE = '92482b223e12e1b31eb2c39e8081f87a7d4ad8cb09b8813100a551ecef41e826'
D4_SOURCES = [
    ('P196.NeutralNineCap.RankDataRecovered.Depth4', 'f29801e379f6037f3637261ce46ace0055018fdd730252d5dbf0e2e954912c1a', 2360740),
    ('P196.NeutralNineCap.RetainedTreeRecovered.Depth4', '090b257aee4ee528767279f6f1441d9721ad6e321d8979563c993517e47ac57f', 750760),
    ('P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4', '100d226a5b260c9a29a746599762c9a55bbc9ca92c0a7c7218a98cd8678e62b7', 2808)]
''')
edit("    assert spec['binding_status'] == 'ACTUAL_INPUTS_FROZEN'\n",'''    assert spec['binding_status'] == 'ACTUAL_INPUTS_FROZEN'
    transport = spec['closed_transport']
    assert set(transport) == {'parts_helper_sha256', 'delta_archive_sha256',
        'delta_archive_bytes', 'pack_receipt_sha256', 'delta_manifest_sha256',
        'parts_manifest_sha256', 'parts_count'}
    for key in ('parts_helper_sha256', 'delta_archive_sha256', 'pack_receipt_sha256',
                'delta_manifest_sha256', 'parts_manifest_sha256'):
        assert isinstance(transport[key], str) and re.fullmatch('[0-9a-f]{64}', transport[key])
    for key in ('delta_archive_bytes', 'parts_count'):
        assert type(transport[key]) is int and transport[key] > 0
    PARTS_HELPER = transport['parts_helper_sha256']
    DELTA_SHA, DELTA_BYTES = transport['delta_archive_sha256'], transport['delta_archive_bytes']
    PACK_RECEIPT, DELTA_MANIFEST = transport['pack_receipt_sha256'], transport['delta_manifest_sha256']
    PARTS_MANIFEST = transport['parts_manifest_sha256']
    part_count = (DELTA_BYTES + 4194303) // 4194304
    assert transport['parts_count'] == part_count
''')
edit("        'assets/intake516_delta_parts/PARTS.json'}",'''        'assets/intake516_delta_parts/PARTS.json', 'assets/native10_source_pins.json',
        'assets/d2_passed_manifest.json', 'assets/d2_assembly_manifest.json',
        'assets/d3_source_manifest.json', 'evidence/d2_manifest_build_receipt.json',
        'evidence/depth3_coverage_source_packet.json', 'evidence/depth4_scope.json'}''')
edit("    assert freeze['reused_pairs'] == 316 and freeze['new_targets'] == 200","    assert freeze['reused_pairs'] == 516 and freeze['new_targets'] == 102")
span("    assert len(order) == 200", "    bundle = files['assets/native10_source.bundle']", '''    assert len(order) == 102 and len(set(order)) == 102 and set(order) == set(pp['modules'])
    assert pp['native_input']['pairs'] == 516
    assert sha(files['assets/native10_source_pins.json']) == freeze['source_plan_sha256']
    assert files['assets/native10_source_pins.json'].stat().st_size == freeze['source_plan_bytes']
    # Bind the actual original277-leaf assembly output; do not render or evaluate it.
    passed_file, assembly_file = files['assets/d2_passed_manifest.json'], files['assets/d2_assembly_manifest.json']
    passed, assembly = json.loads(passed_file.read_text()), json.loads(assembly_file.read_text())
    built = json.loads(files['evidence/d2_manifest_build_receipt.json'].read_text())
    assert built['schema'] == 'e8-complete-d2-passed-manifest-preparation-v1'
    assert built['status'] == 'ACTUAL277_ACCEPTED_LEAVES_BOUND_ASSEMBLER_NOT_RUN'
    assert built['producer_sha256'] == D2_PREPARER and built['assembler_sha256'] == ASSEMBLER
    assert built['manifest_sha256'] == sha(passed_file) and built['manifest_bytes'] == passed_file.stat().st_size
    assert built['leaf_count'] == 277 and built['common_intake_pairs'] == 516
    assert passed['schema'] == 'e8-validrange-passed-leaves-v1'
    assert passed['profile'] == 'depth2_source' and passed['total'] == 219488 and passed['parameter'] is None
    assert passed['namespace'] == 'NeutralNineCap.RangeAssemblies.DepthTwoSource'
    assert passed['predicate'] == 'NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck'
    contract = pp['native_input']; accepted = passed['accepted']
    assert accepted['pairs'] == 516
    for left, right in [('source_plan_sha256','source_plan_sha256'),('receipt_sha256','intake_receipt_sha256'),('modules_sha256','modules_sha256')]:
        assert accepted[left] == contract[right]
    assert assembly['schema'] == 'e8-validrange-grouped-assembly-source-v1'
    assert assembly['status'] == 'SOURCE_READY_NOT_COMPILED' and assembly['generator_sha256'] == ASSEMBLER
    assert assembly['input_manifest_sha256'] == sha(passed_file)
    assert assembly['accepted_intake_helper_sha256'] == pp['intake_sha256']
    assert assembly['profile'] == 'depth2_source' and assembly['parameter'] is None
    assert assembly['predicate'] == passed['predicate'] and assembly['total'] == 219488
    assert assembly['leaf_count'] == 277 and assembly['join_count'] == 276
    assert assembly['max_certificate_imports_per_module'] == 16 and assembly['max_local_join_depth'] <= 4
    assert assembly['target_order'] == order[:21] and set(assembly['generated_modules']) == set(order[:21])
    assert order[20] == 'P196.NeutralNineCap.RangeAssemblies.DepthTwoSource'
    cursor = 0
    assert len(passed['leaves']) == 277
    for leaf in passed['leaves']:
        assert leaf['predicate'] == passed['predicate'] and leaf['parameter'] is None
        assert type(leaf['start']) is int and type(leaf['count']) is int and leaf['start'] == cursor and leaf['count'] > 0
        cursor += leaf['count']
    assert cursor == 219488
    for module in order[:21]:
        a, item = assembly['generated_modules'][module], pp['modules'][module]
        assert a['module'] == module and a['source']['path'] == module.replace('.', '/')+'.lean'
        assert (item['sha256'],item['bytes']) == (a['source']['sha256'],a['source']['bytes'])
        assert item['imports'] == a['imports'] and item['endpoints'] == a['endpoints']
    coverage = json.loads(files['evidence/depth3_coverage_source_packet.json'].read_text())
    assert order[21] == coverage['module'] == 'P196.NeutralNineCap.DepthThreeCoverage'
    item = pp['modules'][order[21]]
    assert item['sha256'] == coverage['source']['sha256'] == COVERAGE_SOURCE and item['bytes'] == 2095
    assert item['imports'] == coverage['imports'] and item['endpoints'] == coverage['endpoints']
    assert item['endpoints'] == ['NeutralNineCap.DepthThreeCoverage.periodic_walk_covered']
    # All77 already emitted D3 composites are exact original5b10 metadata, not new output.
    d3_file = files['assets/d3_source_manifest.json']; assert sha(d3_file) == D3_MANIFEST
    d3 = json.loads(d3_file.read_text()); blocks = d3['new_blocks']
    assert len(blocks) == 77 and [x['module'] for x in blocks] == order[22:99]
    assert d3['new_gap'] == [320,78708] and d3['new_indices'] == 78388 and d3['domain'] == 78964
    for b in blocks:
        item = pp['modules'][b['module']]
        assert (item['sha256'],item['bytes'],item['imports'],item['endpoints']) == (b['source_sha256'],b['bytes'],b['imports'],[b['theorem']])
        assert item['range'] == {'kind':'source','depth':3,'start':b['start'],'count':b['count']}
        assert item['private_intervals'] == b['private_intervals']
    scope4 = json.loads(files['evidence/depth4_scope.json'].read_text())
    assert scope4['target_order'] == order[99:]
    for (module,digest,size), b in zip(D4_SOURCES,scope4['modules']):
        assert module == b['module'] and b['sha256'] == digest and b['bytes'] == size
        item = pp['modules'][module]
        for key in ('sha256','bytes','imports','endpoints','classification','definition_only','new_mathematical_credit'):
            assert item[key] == b[key]
    assert len(scope4['modules']) == 3
    for index,module in enumerate(order):
        item = pp['modules'][module]; assert item['module'] == module
        path = relative(item['path']); assert path == 'research/checkpoints/e8-prefix-certificate-recovery/sources/'+module.replace('.','/')+'.lean'
        p = ROOT/'repo'/path
        assert p == p.resolve() and p.is_file() and not p.is_symlink()
        assert p.stat().st_size == item['bytes'] and sha(p) == item['sha256']
        if index != 99:
            assert item['classification'] == 'NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE'
            assert item.get('definition_only',False) is False and item['new_mathematical_credit'] is True
    data4 = pp['modules'][order[99]]
    assert data4['classification'] == 'EXACT_RECOVERED_LITERAL_DATA_DEFINITIONS_PENDING_KERNEL'
    assert data4['definition_only'] is True and data4['new_mathematical_credit'] is False
    assert data4['literal_evidence'] == scope4['modules'][0]['literal_evidence']
    endpoint_counts = [len(pp['modules'][m]['endpoints']) for m in order]
    assert endpoint_counts == [1]*20 + [2,1] + [1]*77 + [0,5,2] and sum(endpoint_counts) == 107
''')
edit("    assert parts['chunk_bytes'] == 4194304 and len(parts['parts']) == 7","    assert parts['chunk_bytes'] == 4194304 and len(parts['parts']) == part_count")
edit("    for i, b in enumerate(parts['parts']):\n", "    whole = hashlib.sha256(); total_bytes = 0\n    for i, b in enumerate(parts['parts']):\n")
edit("        assert part.stat().st_size == b['bytes'] and sha(part) == b['sha256']\n",'''        assert part.stat().st_size == b['bytes']
        piece = hashlib.sha256(); count = 0
        with part.open('rb') as stream:
            for block in iter(lambda: stream.read(1048576), b''):
                piece.update(block); whole.update(block); count += len(block)
        assert count == b['bytes'] and piece.hexdigest() == b['sha256']; total_bytes += count
    assert total_bytes == DELTA_BYTES and whole.hexdigest() == DELTA_SHA
    original_parts = base/OLD/'reassemble_delta_parts.py'
    assert sha(original_parts) == ORIGINAL_PARTS_HELPER
    parts_source = original_parts.read_text()
    for before, after in [
        ("ZIP_SHA='23e6005bc002284129513fe2c5469d7be254682d87f4249ba8ce5986bbb9b710'", "ZIP_SHA='"+DELTA_SHA+"'"),
        ('ZIP_BYTES=26377287', 'ZIP_BYTES='+str(DELTA_BYTES)),
        ('e8-intake316-delta-opaque-parts-v1', 'e8-intake516-delta-opaque-parts-v1'),
        ("len(m['parts'])==7", "len(m['parts'])=="+str(part_count))]:
        parts_source = replace_exact(parts_source,before,after)
    assert files['reassemble_delta_parts.py'].read_text() == parts_source
''')
edit('proof.update(accepted_input_pairs=316','proof.update(accepted_input_pairs=516')
edit('target_count=200, target_order=order','target_count=102, target_order=order')
edit("        ('intake282', 'intake516', 2),\n        ('accepted282', 'accepted316', 2),\n        ('original282', 'original316', 3),\n        ('Thirty-four', 'Two hundred', 1),", "        ('intake316', 'intake516', 2),\n        ('accepted316', 'accepted516', 2),\n        ('original316', 'original516', 3),\n        ('Two hundred', 'One hundred two', 1),")
span("    (prefix / 'README.md').write_text(","    inventory = []",'''    (prefix / 'README.md').write_text(
        '# E8 native10 exact certificate continuation payload\\n\\n'
        'Status: SOURCE_FROZEN_PROOF_GATE_NOT_RUN. Actual516 accepted inputs are '
        'bound to102 pending targets/107 printed endpoints:21 D2 grouped assemblies, '
        'one DepthThreeCoverage consumer,77 exact emitted D3 composites, then '
        'original Data4, Tree4 和 new ProductionDepth4. Data4 is definition-only '
        'with zero mathematical endpoints; its strict/import audit is preserved.\\n\\n'
        'All future input pins were required from closed actual metadata before '
        'this payload was emitted. The original243 base archive 和 prefix6 helpers '
        'remain byte-identical. '+str(part_count)+' opaque parts reconstruct the '
        'exact '+str(DELTA_BYTES)+'-byte delta ZIP, SHA256 '+DELTA_SHA+'. '
        'Original b00 validation of the restored516 tree remains mandatory before '
        'unchanged b9fc strict build, same-object replay 和 endpoint audit.\\n\\n'
        'Runtime pins, branch/first-attempt guards, limits, failure retention 和 '
        'artifact uploads are unchanged. No parent input is compiled or replayed. '
        'This builder invokes no helper, intake, Lean, checker, predicate, graph '
        'query, Git mutation or workflow. Pending targets require actual individual '
        'receipts before acceptance. HeadRigid7 is not claimed; P196 is undecided.\\n')
''')
edit("'accepted_input':pp['native_input'], 'target_count':200,\n        'depth_two_source_indices':202400, 'depth_three_source_indices':0,", "'accepted_input':pp['native_input'], 'target_count':102, 'endpoint_count':107,\n        'depth_two_grouped_assembly_modules':21, 'depth_three_coverage_modules':1,\n        'depth_three_source_modules':77, 'depth_three_source_indices':78388,\n        'depth_four_modules':3, 'depth_four_literal_definition_modules':1,")
edit("        'delta_parts':7, 'publication_files':inventory,", "        'delta_parts':part_count, 'closed_transport':transport, 'publication_files':inventory,")
reverse=s
for x in reversed(edits):
 assert reverse.count(x['new'])==x['count'],('inverse',x['new'][:100],reverse.count(x['new']),x['count'])
 reverse=reverse.replace(x['new'],x['old'])
assert reverse==old
ast.parse(s)
for name in ['sha','relative','pinned','writej','copy','replace_exact']:
 def body(t):
  n=next(n for n in ast.parse(t).body if isinstance(n,ast.FunctionDef) and n.name==name);return ast.get_source_segment(t,n)
 assert body(old)==body(s),name
out=T/'build_bound_payload.py';assert not out.exists();out.write_text(s)
record={'schema':'e8-native10-builder-source-exact-inverse-v1','baseline_sha256':hashlib.sha256(old.encode()).hexdigest(),'source_sha256':hashlib.sha256(s.encode()).hexdigest(),'source_bytes':len(s.encode()),'edit_groups':len(edits),'edits':edits,'inverse_byte_exact':True,'unchanged_helper_functions':['sha','relative','pinned','writej','copy','replace_exact'],'AST_ONLY_PASS':True,'builder_invocations':0}
(T/'EXACT_INVERSE.json').write_text(json.dumps(record,sort_keys=True,indent=2)+'\n')
(T/'native9_to_native10.diff').write_text(''.join(difflib.unified_diff(old.splitlines(True),s.splitlines(True),fromfile='native9/build_bound_payload.py',tofile='native10/build_bound_payload.py')))
print(json.dumps({k:v for k,v in record.items() if k!='edits'}))
