from pathlib import Path
import ast, difflib, hashlib, json
HERE=Path(__file__).resolve().parent
MAIN=Path('/workspace/library-files/.scratch-e8-main-integration-v1')
OLD=Path('/workspace/library-files/.scratch-e8-public-native10-continuation')
OUT=HERE/'catalog_repair_v1'
assert not OUT.exists()
(OUT/'baseline/tools').mkdir(parents=True)
(OUT/'proposed/tools').mkdir(parents=True)
source=(MAIN/'tools/research_catalog.py').read_text()
test=(MAIN/'tools/test_research_catalog.py').read_text()
edits=[
 ("    if path.endswith('.lean'): return 'registered-lean-source'\n",
  "    if path.endswith('.lean'):\n        return ('registered-lean-source' if path.startswith('lean/P196/')\n                else 'non-active-lean-source-unverified')\n"),
 ("    active = {p for p in paths if p.endswith('.lean')}\n",
  "    # Match tools/verify.py: checkpoint and audit copies are inventory only.\n    active = {p for p in paths if p.startswith('lean/P196/') and p.endswith('.lean')}\n"),
 ("               'evidence_status': '', 'context_documents': '', 'canonical_alias': aliases.get(path, '')}\n        text = None\n",
  "               'evidence_status': '', 'context_documents': '', 'canonical_alias': aliases.get(path, '')}\n        if path.endswith('.lean') and path not in active:\n            row['kind'] = 'non-active-lean-source'\n        text = None\n"),
 ("                row['registered_projects'] = ';'.join(sorted(owners.get(path[5:-5].replace('/', '.'), [])))\n",
  "                if path in active:\n                    row['registered_projects'] = ';'.join(sorted(owners.get(path[5:-5].replace('/', '.'), [])))\n"),
 ("    missing_imports = [(path, module) for path, module in imports\n",
  "    active_imports = [(path, module) for path, module in imports if path in active]\n    missing_imports = [(path, module) for path, module in active_imports\n"),
 ("    archives = scan_archives(archive_paths, hashes)\n",
  "    active_hashes = {digest: [path for path in matches if path in active]\n                     for digest, matches in hashes.items()}\n    archives = scan_archives(archive_paths, active_hashes)\n"),
 ("'repository_import_edges_checked': sum(m.startswith('P196.') or m == 'P196' for _, m in imports),",
  "'repository_import_edges_checked': sum(m.startswith('P196.') or m == 'P196' for _, m in active_imports),"),
 ("'verification_note': 'Inventory is not a Lean verification; see docs/VERIFICATION.md.'",
  "'verification_note': 'Inventory is not a Lean verification. Lean sources outside lean/P196/ are non-active and unverified by the active project; historical receipts retain their separate scope. See docs/VERIFICATION.md.'"),
 ("              'Use [projects.json](catalog/projects.json) for endpoints and modules,",
  "              '**Active Lean boundary:** only `lean/P196/` is checked against the registry and for complete repository imports. Other Lean source paths are categorized as `non-active-lean-source`, fully fingerprinted and have their parsed imports recorded; they are unverified by the active project. This includes checkpoint copies, audit inputs and aggregate files. Historical verification receipts retain their separate scope.\\n',\n              'Use [projects.json](catalog/projects.json) for endpoints and modules,"),
]
new=source
for old,replacement in edits:
    assert new.count(old)==1,old
    new=new.replace(old,replacement)
inverse=new
for old,replacement in reversed(edits):
    assert inverse.count(replacement)==1,replacement
    inverse=inverse.replace(replacement,old)
assert inverse==source
old_test=(OLD/'tools/test_research_catalog.py').read_text()
start=old_test.index('    def test_checkpoint_lean_copies_are_inventoried_but_not_active(self):')
end=old_test.index('    def test_plain_text_is_indexed_without_becoming_a_proved_theorem(self):',start)
block=old_test[start:end]
block=block.replace('                           "registered_projects", "imports"])',
                    '                           "registered_projects", "imports", "area", "evidence_status",\n                           "context_documents", "canonical_alias"])')
block=block.replace('                self.assertEqual(rows[name]["registered_projects"], "")\n',
                    '                self.assertEqual(rows[name]["registered_projects"], "")\n                self.assertEqual(rows[name]["evidence_status"], "non-active-lean-source-unverified")\n')
block=block.replace('        self.assertEqual(rows["lean/P196/Fixture.lean"]["kind"], "lean-source")\n',
                    '        self.assertEqual(rows["lean/P196/Fixture.lean"]["kind"], "lean-source")\n        self.assertEqual(rows["lean/P196/Fixture.lean"]["evidence_status"], "registered-lean-source")\n')
anchor='    def test_explicitly_reviewed_log_is_indexed_without_promoting_other_logs(self):'
assert test.count(anchor)==1 and '\nimport csv\n' not in test
newtest=test.replace('import copy\n','import copy\nimport csv\n',1).replace(anchor,block+anchor,1)
assert newtest.replace(block,'',1).replace('import csv\n','',1)==test
def methods(s):
    out={}
    for cls in ast.parse(s).body:
        if isinstance(cls,ast.ClassDef):
            for f in cls.body:
                if isinstance(f,(ast.FunctionDef,ast.AsyncFunctionDef)):
                    out[(cls.name,f.name)]=ast.get_source_segment(s,f)
    return out
before=methods(test);after=methods(newtest)
assert all(after[k]==v for k,v in before.items())
for name,old,newtext in [('research_catalog.py',source,new),('test_research_catalog.py',test,newtest)]:
    ast.parse(newtext)
    (OUT/'baseline/tools'/name).write_text(old)
    (OUT/'proposed/tools'/name).write_text(newtext)
    (OUT/(name+'.diff')).write_text(''.join(difflib.unified_diff(old.splitlines(True),newtext.splitlines(True),fromfile='a/tools/'+name,tofile='b/tools/'+name)))
def pin(path):
    b=path.read_bytes();return {'path':str(path),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
record={'schema':'e8-current-main-catalog-forward-port-v1','status':'SOURCE_PREPARED_NOT_INSTALLED_NOT_EXECUTED',
        'base_commit':'ea8c5207a8efd4a57f02635ca548d110665ac9e3','existing_checked_origin_commit':'a6241fb3e9b11c12e4300801a3624ce55da632d7',
        'published_origin':'8f8cfebc493bf193cd3d1325a00d1729aac4bba4','exact_source_inverse':True,'source_replacement_count':len(edits),
        'existing_test_method_count':len(before),'all_existing_test_methods_byte_identical':True,
        'new_test_methods':[list(k) for k in after.keys()-before.keys()],
        'test_forward_port_adjustments':'Preserve current eleven-column FILE_FIELDS; assert new evidence-status boundary. The four original regression scenarios and active failure conditions remain unchanged.',
        'unchanged_current_surfaces':['OUTPUTS','global kind','FILE_FIELDS','ARCHIVE_FIELDS','source_coverage and annotations','full hashes duplicate groups','canonical verify.py and registry/axiom policies'],
        'new_current_surface':'file_evidence_status labels outside-active Lean copies non-active/unverified rather than registered.',
        'source_edits':[{'old':a,'new':b} for a,b in edits],
        'files':[pin(x) for x in sorted(OUT.rglob('*')) if x.is_file()],
        'proof_calls':0,'test_or_catalog_executions_of_proposed_bytes':0}
(OUT/'SOURCE_RECONCILIATION.json').write_text(json.dumps(record,indent=2,sort_keys=True)+'\n')
print(json.dumps({k:record[k] for k in ['status','source_replacement_count','existing_test_method_count','all_existing_test_methods_byte_identical','new_test_methods']}))
print(json.dumps([pin(OUT/'proposed/tools'/x) for x in ['research_catalog.py','test_research_catalog.py']]))
