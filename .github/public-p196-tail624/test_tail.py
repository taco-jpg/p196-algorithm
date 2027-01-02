#!/usr/bin/env python3
"""Twenty owned local Git/parser cases. Synthetic bindings grant no production authority."""
import base64,contextlib,copy,hashlib,importlib.util,io,json,subprocess,tempfile,unittest
from pathlib import Path
from unittest.mock import patch
spec=importlib.util.spec_from_file_location('tail_collector',Path(__file__).with_name('collect_tail.py'))
T=importlib.util.module_from_spec(spec);spec.loader.exec_module(T);R=T.R;C=T.C
class TailCases(unittest.TestCase):
    def setUp(self):
        self.tmp=tempfile.TemporaryDirectory(prefix='p196-tail624-owned-');self.root=Path(self.tmp.name);self.repo=self.root/'repo';self.repo.mkdir()
        self.git('init','--quiet','-b','fixture');self.git('config','user.name','Owned finite tail fixture');self.git('config','user.email','fixture@example.invalid')
        self.put('keep',b'unchanged\n');self.base=self.commit('base')
    def tearDown(self):self.tmp.cleanup()
    def git(self,*args,data=None):return subprocess.run(['git','-C',str(self.repo),*args],input=data,capture_output=True,check=True,timeout=30).stdout
    def put(self,path,body):
        p=self.repo/path;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(body)
    def commit(self,name):
        self.git('add','-A');self.git('commit','--quiet','-m',name);h=self.git('rev-parse','HEAD').decode().strip();return C.native_commit(h,self.git('cat-file','commit',h))
    def history(self):
        self.put('a/b/c/x',b'one');a=self.commit('one');self.put('a/b/c/x',b'two');self.put('other',b'other');b=self.commit('two')
        (self.repo/'a/b/c/x').unlink();c=self.commit('three')
        return [{k:r[k] for k in ('sha','tree','parents')} for r in (a,b,c)]
    def owned_binding(self):
        collector=C.pin(Path(T.__file__).read_bytes())
        interface=dict(files={T.PREFIX+'/collect_tail.py':collector,T.PREFIX+'/METADATA.json':T.METADATA})
        value=dict(schema='p196.tail624.Root-native-history.v1',status='ROOT_SELECTED_SEPARATE_FINITE_HISTORY',interval=T.INTERVAL,
          base_files=T.BASE_FILES,limits=C.LIMITS.copy(),partition_profile=R.PROFILE.copy(),collector=collector,metadata=T.METADATA,
          interface=C.pin(b'owned interface'),expected_branch='refs/heads/organization/owned-local-fixture',expected_ci_parent=self.base['sha'],
          existing_CI_tree=self.base['tree'],existing_CI_files=1,expected_run_number=1,expected_attempt=1,original_Actions_requests=0,
          source_mutations=False,ref_mutations=False,current_Lean_acceptance=None,manifest_admission=False)
        return value,interface,collector
    def check_binding(self,value,interface,collector):
        raw=C.encoded(value);return T.validate_binding(raw,hashlib.sha256(raw).hexdigest(),interface,collector)
    def test01_whole_selected624_metadata_and625_domain(self):
        raw=Path(T.__file__).with_name('METADATA.json').read_bytes();rows=T.metadata_rows(raw)
        self.assertEqual(len(rows),624);self.assertEqual(rows[0]['parents'],[T.INTERVAL['base']]);self.assertEqual(rows[-1]['sha'],T.INTERVAL['target'])
        self.assertEqual(len({T.INTERVAL['base']}|{r['sha'] for r in rows}),625)
    def test02_metadata_byte_tampering_refused(self):
        raw=Path(T.__file__).with_name('METADATA.json').read_bytes()
        for changed in (raw+b' ',raw.replace(b'624',b'623',1)):
            with self.assertRaisesRegex(ValueError,'paginated'):T.metadata_rows(changed)
    def test03_complete_real_native_records_and_order(self):
        rows=self.history();records=T.capture_commits(self.repo,rows,self.base['sha'],self.base['tree'])
        self.assertEqual(len(records),4);self.assertEqual(records[0],self.base)
        for record in records:self.assertEqual(C.native_commit(record['sha'],base64.b64decode(record['raw_base64'])),record)
        self.assertEqual([r['sha'] for r in records[1:]],[r['sha'] for r in rows])
    def test04_native_body_tamper_refused(self):
        rows=self.history()
        with patch.object(C,'batch_objects',return_value=[b'wrong']*4),self.assertRaisesRegex(ValueError,'native commit identity'):
            T.capture_commits(self.repo,rows,self.base['sha'],self.base['tree'])
    def test05_native_metadata_parent_or_duplicate_refused(self):
        rows=self.history();bad=copy.deepcopy(rows);bad[1]['parents']=[self.base['sha']]
        with self.assertRaisesRegex(ValueError,'one-parent'):T.capture_commits(self.repo,bad,self.base['sha'],self.base['tree'])
        with self.assertRaisesRegex(ValueError,'Distinct'):T.capture_commits(self.repo,rows+[rows[0]],self.base['sha'],self.base['tree'])
    def test06_retained_boundary_full_native_identity(self):
        rows=self.history();body=base64.b64decode(self.base['raw_base64']);p=dict(bytes=len(body),sha256=hashlib.sha256(body).hexdigest())
        self.assertEqual(T.capture_commits(self.repo,rows,self.base['sha'],self.base['tree'],p)[0],self.base)
        for bad in ({**p,'bytes':len(body)+1},{**p,'sha256':'0'*64}):
            with self.assertRaisesRegex(ValueError,'boundary native'):T.capture_commits(self.repo,rows,self.base['sha'],self.base['tree'],bad)
    def test07_complete_base_parts_two_streams_and_typed_root(self):
        d=C.Delivery(self.root/'base');rows,f=T.capture_base(self.repo,self.base['sha'],self.base['tree'],1,d)
        self.assertEqual(f.count,1);self.assertEqual(f.root,self.base['tree'])
        manifest=C.strict((d.root/'base/manifest.json').read_bytes())
        for name,sized in [('plain',False),('sized',True)]:
            v=manifest['raw_streams'][name];body=b''.join((d.root/x['path']).read_bytes() for x in v['parts'])
            self.assertEqual(C.pin(body),v['whole']);self.assertEqual(C.parse_inventory(body,sized),rows if sized else {p:{k:r[k] for k in ('mode','type','git_blob')} for p,r in rows.items()})
        for path,pin in d.outputs.items():self.assertEqual(C.pin((d.root/path).read_bytes()),pin)
    def test08_wrong_complete_base_root_or_count_refused(self):
        for i,(tree,count) in enumerate([('f'*40,1),(self.base['tree'],2)]):
            d=C.Delivery(self.root/('wrong'+str(i)))
            with self.assertRaisesRegex(ValueError,'root and cardinality'):T.capture_base(self.repo,self.base['sha'],tree,count,d)
            self.assertTrue((d.root/'base/observed-streams.json').is_file());self.assertFalse((d.root/'base/manifest.json').exists())
    def test09_incomplete_base_stream_retained_before_refusal(self):
        plain=self.git('ls-tree','-r','-z',self.base['sha'])[:-1];sized=self.git('ls-tree','-r','-z','-l',self.base['sha']);d=C.Delivery(self.root/'truncated')
        with patch.object(C,'git',side_effect=[plain,sized]),self.assertRaises(ValueError):T.capture_base(self.repo,self.base['sha'],self.base['tree'],1,d)
        observed=C.strict((d.root/'base/observed-streams.json').read_bytes())
        self.assertEqual(b''.join((d.root/p['path']).read_bytes() for p in observed['raw_streams']['plain']['parts']),plain)
    def test10_plain_sized_base_domain_disagreement_refused(self):
        plain=self.git('ls-tree','-r','-z',self.base['sha']);sized=self.git('ls-tree','-r','-z','-l',self.base['sha']).replace(b'\tkeep\0',b'\tother\0')
        with patch.object(C,'git',side_effect=[plain,sized]),self.assertRaisesRegex(ValueError,'streams agree'):
            T.capture_base(self.repo,self.base['sha'],self.base['tree'],1,C.Delivery(self.root/'mismatch'))
    def test11_disjoint_source_control_evidence_paths(self):
        T.ensure_paths(self.root/'source',self.root/'ci',self.root/'evidence')
        for paths in [(self.root,self.root,self.root/'e'),(self.root/'s',self.root/'s'/'c',self.root/'e'),(self.root/'s',self.root/'c',self.root)]:
            with self.assertRaisesRegex(ValueError,'Disjoint'):T.ensure_paths(*paths)
    def test12_owned_binding_parser_and_external_digest(self):
        value,interface,collector=self.owned_binding();self.assertEqual(self.check_binding(value,interface,collector),value)
        raw=C.encoded(value)
        with self.assertRaisesRegex(ValueError,'Externally'):T.validate_binding(raw,'0'*64,interface,collector)
    def test13_wrong_scope_cap_count_and_boolean_refused(self):
        value,interface,collector=self.owned_binding();variants=[]
        for key,bad in [('schema','p196.latest663.Root-partitioned-continuation.v1'),('base_files',True),('expected_run_number',True),('expected_attempt',2),('original_Actions_requests',True),('source_mutations',True),('manifest_admission',True)]:
            v=copy.deepcopy(value);v[key]=bad;variants.append(v)
        v=copy.deepcopy(value);v['limits']['inventory_paths']+=1;variants.append(v)
        v=copy.deepcopy(value);v['partition_profile']['checkpoint_edges']+=1;variants.append(v)
        v=copy.deepcopy(value);v['interval']['commits']=663;variants.append(v)
        v=copy.deepcopy(value);v['extra']='unexpected';variants.append(v)
        for v in variants:
            with self.subTest(keys=v),self.assertRaises(ValueError):self.check_binding(v,interface,collector)
    def test14_main_branch_and_unselected_branch_shapes_refused(self):
        value,interface,collector=self.owned_binding()
        for branch in ('refs/heads/main','refs/heads/organization/../main','refs/heads/organization//x','organization/owned'):
            with self.subTest(branch=branch),self.assertRaises(ValueError):self.check_binding({**value,'expected_branch':branch},interface,collector)
    def test15_whole_literal_controls_tamper_and_symlink_refused(self):
        p=self.root/'control';p.write_bytes(b'complete');pin=C.pin(p.read_bytes());self.assertEqual(R.checked_file(self.root,'control',pin),b'complete')
        p.write_bytes(b'changed')
        with self.assertRaises(ValueError):R.checked_file(self.root,'control',pin)
        link=self.root/'link';link.symlink_to(p)
        with self.assertRaises(ValueError):R.checked_file(self.root,'link',C.pin(b'changed'))
    def test16_fresh_native_capture_then_literal_full_engine(self):
        rows=self.history();records=T.capture_commits(self.repo,rows,self.base['sha'],self.base['tree']);d=C.Delivery(self.root/'complete');before=C.observe(self.repo)
        initial,forest=T.capture_base(self.repo,self.base['sha'],self.base['tree'],1,d)
        with contextlib.redirect_stdout(io.StringIO()):r=R.collect_partitioned(self.repo,rows,records,initial,forest,self.base['sha'],self.base['tree'],rows[-1]['sha'],rows[-1]['tree'],d,2)
        self.assertEqual(r['edges'],3);self.assertEqual(r['native_commits'],4);self.assertEqual(r['operations'],dict(A=2,M=1,D=1));self.assertTrue(r['all_forward_inverse_roots']);self.assertTrue(r['all_actual_native_providers']);self.assertEqual(before,C.observe(self.repo))
    def test17_failure_preserves_preceding_closed_checkpoint(self):
        rows=self.history();records=T.capture_commits(self.repo,rows,self.base['sha'],self.base['tree']);d=C.Delivery(self.root/'failed');initial,forest=T.capture_base(self.repo,self.base['sha'],self.base['tree'],1,d);old=R.authenticated_diff
        def fail(source,before,after,cache):
            if after==rows[1]['sha']:raise ValueError('Owned second-edge refusal')
            return old(source,before,after,cache)
        with patch.object(R,'authenticated_diff',side_effect=fail),contextlib.redirect_stdout(io.StringIO()),self.assertRaisesRegex(ValueError,'second-edge'):
            R.collect_partitioned(self.repo,rows,records,initial,forest,self.base['sha'],self.base['tree'],rows[-1]['sha'],rows[-1]['tree'],d,1)
        self.assertEqual(C.strict((d.root/'checkpoints/0001.json').read_bytes())['closed_range'],[1,1]);self.assertFalse((d.root/'checkpoints/0002.json').exists())
    def test18_all_original_limits_and_partition_refusals(self):
        self.assertEqual((C.LIMITS['inventory_paths'],C.LIMITS['file_bytes'],C.LIMITS['evidence_bytes'],C.LIMITS['cpu_seconds']),(200000,100663296,2147483648,600))
        with patch.dict(C.LIMITS,dict(git_stdout=2)),self.assertRaises(ValueError):
            T.capture_base(self.repo,self.base['sha'],self.base['tree'],1,C.Delivery(self.root/'bounded'))
        with self.assertRaises(ValueError):T.capture_base(self.repo,self.base['sha'],self.base['tree'],True,C.Delivery(self.root/'bool'))
    def ci_fixture(self):
        template='sha=@ROOT_SHA256@\nbranch=@EXISTING_BRANCH@\n';new=[T.PREFIX+'/collect_tail.py',T.PREFIX+'/METADATA.json',T.PREFIX+'/test_tail.py']
        bodies={p:('owned '+str(i)+'\n').encode() for i,p in enumerate(new)};workflow='.github/workflows/p196-tail624-history.yml'
        interface=dict(files={p:C.pin(b) for p,b in bodies.items()},new_source_paths=new,workflow_path=workflow,workflow_template_text=template,workflow_template=C.pin(template.encode()),operation_paths=new+[T.PREFIX+'/INTERFACE.json',T.PREFIX+'/ROOT.json',workflow])
        binding=dict(expected_branch='refs/heads/organization/owned-local-fixture',expected_ci_parent=self.base['sha'],existing_CI_tree=self.base['tree'],existing_CI_files=1)
        ir=C.encoded(interface);br=C.encoded(binding);bodies.update({T.PREFIX+'/INTERFACE.json':ir,T.PREFIX+'/ROOT.json':br,workflow:template.replace('@ROOT_SHA256@',hashlib.sha256(br).hexdigest()).replace('@EXISTING_BRANCH@','organization/owned-local-fixture').encode()})
        for p,b in bodies.items():self.put(p,b)
        current=self.commit('six additions');return current,br,binding,ir,interface
    def test19_exact_six_ci_additions_and_parent_inventory(self):
        head,br,b,ir,i=self.ci_fixture();result=T.verify_ci_domain(self.repo,head['sha'],br,b,ir,i)
        self.assertEqual(result['additions'],6);self.assertTrue(result['all_prior_files_literal']);self.assertEqual(result['parent_files'],1)
    def test20_extra_ci_change_or_workflow_checksum_refused(self):
        head,br,b,ir,i=self.ci_fixture();self.put('unselected',b'not selected');extra=self.commit('extra')
        with self.assertRaisesRegex(ValueError,'unrelated'):T.verify_ci_domain(self.repo,extra['sha'],br,b,ir,i)
        self.put(i['workflow_path'],b'wrong current workflow');wrong=self.commit('wrong workflow')
        with self.assertRaisesRegex(ValueError,'retained file'):T.verify_ci_domain(self.repo,wrong['sha'],br,b,ir,i)
if __name__=='__main__':unittest.main(verbosity=2)
