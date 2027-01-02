#!/usr/bin/env python3
"""Owned real-Git and refusal cases; no authoritative Root selection or endpoint."""
import base64,contextlib,copy,gzip,hashlib,importlib.util,io,json,os,subprocess,tempfile,unittest
from pathlib import Path
from unittest.mock import patch
spec=importlib.util.spec_from_file_location('partitioned_resume',Path(__file__).with_name('resume.py'))
R=importlib.util.module_from_spec(spec);spec.loader.exec_module(R);C=R.C
class PartitionedHistory(unittest.TestCase):
    def setUp(self):
        self.tmp=tempfile.TemporaryDirectory(prefix='p196-partitioned-history-fixture-');self.root=Path(self.tmp.name);self.repo=self.root/'repo';self.repo.mkdir()
        self.git('init','--quiet','-b','fixture');self.git('config','user.name','Owned finite fixture');self.git('config','user.email','fixture@example.invalid')
        (self.repo/'keep').write_text('unchanged\n');self.base=self.commit('base')
    def tearDown(self):self.tmp.cleanup()
    def git(self,*args,data=None):return subprocess.run(['git','-C',str(self.repo),*args],input=data,capture_output=True,check=True,timeout=30).stdout
    def commit(self,label):
        self.git('add','-A');self.git('commit','--quiet','-m',label);h=self.git('rev-parse','HEAD').decode().strip();return C.native_commit(h,self.git('cat-file','commit',h))
    def row(self,b=b'x',mode='100644'):return dict(mode=mode,type='blob',git_blob=C.object_id('blob',b),bytes=len(b))
    def inventory(self,commit='HEAD'):return C.parse_inventory(self.git('ls-tree','-r','-z','-l',commit),True)
    def put(self,path,body):
        p=self.repo/path;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(body)
    def history(self):
        initial=self.inventory();self.put('a/b/c/file','one');a=self.commit('one');self.put('a/b/c/file','two');self.put('d/e/f/other','other');b=self.commit('two')
        (self.repo/'a/b/c/file').unlink();c=self.commit('three');return initial,[{k:r[k] for k in ('sha','tree','parents')} for r in (a,b,c)],[self.base,a,b,c]
    def collect(self,initial,rows,commits,name='evidence',batch=2):
        d=C.Delivery(self.root/name)
        with contextlib.redirect_stdout(io.StringIO()):result=R.collect_partitioned(self.repo,rows,commits,initial,R.Forest.from_rows(initial),self.base['sha'],self.base['tree'],rows[-1]['sha'],rows[-1]['tree'],d,batch)
        return result,d
    def test01_complete_real_history_and_actual_native_objects(self):
        initial,rows,commits=self.history();before=C.observe(self.repo);r,d=self.collect(initial,rows,commits)
        self.assertEqual(r['operations'],dict(A=2,M=1,D=1));self.assertEqual(r['edges'],3);self.assertEqual((r['base_files'],r['target_files']),(1,2))
        self.assertTrue(r['all_forward_inverse_roots']);self.assertTrue(r['all_actual_native_providers']);self.assertEqual(before,C.observe(self.repo));self.assertEqual(len(r['closed_checkpoints']),2)
        for name,p in d.outputs.items():self.assertEqual(C.pin((d.root/name).read_bytes()),p)
    def test02_200001_real_native_leaves_in_bounded_partitions(self):
        h=self.git('hash-object','-w','--stdin',data=b'').decode().strip();r=dict(mode='100644',type='blob',git_blob=h,bytes=0)
        rows={('a/b/c/' if i<100001 else 'd/e/f/')+f'n{i:06}':r for i in range(200001)};f=R.Forest.from_rows(rows)
        self.assertEqual(f.count,200001);self.assertLessEqual(max(len(p.rows) for p in f.parts.values()),200000)
        for path in f.ids():
            sha,raw=f.native(path);self.assertEqual(self.git('hash-object','-w','-t','tree','--stdin',data=raw).decode().strip(),sha)
        commit=self.git('commit-tree',f.root,'-p',self.base['sha'],data=b'Owned large boundary\n').decode().strip();raw=self.git('ls-tree','-r','-z','-l',commit)
        with self.assertRaisesRegex(ValueError,'inventory bound'):C.parse_inventory(raw,True)
        actual=R.complete_target(self.repo,commit,f.root,C.Delivery(self.root/'large'));self.assertTrue(actual.equals(f));self.assertEqual(actual.count,200001)
    def test03_single_partition_and_shallow_overflow_refused(self):
        r=self.row()
        with self.assertRaisesRegex(ValueError,'partition path bound'):R.Forest.from_rows({f'a/b/c/n{i:06}':r for i in range(200001)})
        with patch.dict(C.LIMITS,dict(inventory_paths=2)):
            with self.assertRaises(ValueError):R.Forest.from_rows({str(i):r for i in range(3)})
            f=R.Forest.from_rows({'a/b/c/one':r,'a/b/c/two':r})
            with self.assertRaisesRegex(ValueError,'inventory throughout'):f.apply([dict(path='a/b/c/three',kind='A',before=None,after=r)])
    def test04_file_cone_transition_and_inverse(self):
        a=self.row(b'a');b=self.row(b'b');f=R.Forest.from_rows({'a/b/c':a});old=f.root
        ops=[dict(path='a/b/c',kind='D',before=a,after=None),dict(path='a/b/c/d',kind='A',before=None,after=b)]
        f.apply(ops);self.assertEqual(f.root,C.NativeTree({'a/b/c/d':b}).ids['']);after=f.root;f.apply(ops,True);self.assertEqual(f.root,old);f.apply(ops);self.assertEqual(f.root,after)
    def test05_duplicate_preimage_kind_and_collision_refused(self):
        a=self.row()
        cases=[[dict(path='a/b/c/x',kind='M',before={**a,'bytes':99},after=a)], [dict(path='q',kind='A',before=None,after=a)]*2,
          [dict(path='z',kind='M',before=None,after=a)],[dict(path='a',kind='A',before=None,after=a)]]
        for ops in cases:
            with self.subTest(ops=ops),self.assertRaises(ValueError):R.Forest.from_rows({'a/b/c/x':a}).apply(ops)
    def test06_duplicate_across_parts_and_truncation_refused(self):
        h=self.row()['git_blob'].encode();record=b'100644 blob '+h+b' 1\ta/b/c/x\0'
        with patch.dict(C.LIMITS,dict(pack_bytes=len(record))):
            with self.assertRaisesRegex(ValueError,'duplicate leaf across'):R.partitioned_inventory(record+record,True)
        for raw in (record[:-1],b'100644 blob '+h+b' 1\t../bad\0'):
            with self.assertRaises(ValueError):R.partitioned_inventory(raw,True)
    def test07_plain_sized_partition_mismatch_refused(self):
        plain=self.git('ls-tree','-r','-z','HEAD');sized=self.git('ls-tree','-r','-z','-l','HEAD').replace(b'\tkeep\0',b'\tother\0')
        with patch.object(C,'git',side_effect=[plain,sized]),self.assertRaisesRegex(ValueError,'streams agree'):R.complete_target(self.repo,'HEAD',self.base['tree'],C.Delivery(self.root/'bad'))
    def test08_target_root_and_native_body_tamper_refused(self):
        with self.assertRaisesRegex(ValueError,'inventory root'):R.complete_target(self.repo,'HEAD','f'*40,C.Delivery(self.root/'bad'))
        f=R.Forest.from_rows(self.inventory());wanted=R.provider_candidates(f,f.ids())
        with patch.object(C,'batch_objects',return_value=[b'wrong']*len(wanted)),self.assertRaisesRegex(ValueError,'body equality'):R.close_providers(self.repo,wanted,{},C.Delivery(self.root/'provider'),'native')
    def test09_types_modes_sizes_and_partition_membership_refused(self):
        a=self.row()
        for row in [{**a,'mode':'120000'},{**a,'type':'tree'},{**a,'bytes':True},{**a,'bytes':-1},{**a,'git_blob':'x'*40}]:
            with self.subTest(row=row),self.assertRaises(ValueError):R.Forest.from_rows({'x':row})
        for buckets in [{'a/b':{'x':a}},{'a/b/c':{'../x':a}},{'':{'a/b/c/d':a}}]:
            with self.assertRaises(ValueError):R.Forest(buckets)
    def test10_retained_full_base_and_native_commits_roundtrip(self):
        raw=(R.D/'SEED.json').read_bytes();seed,body,inv,f,commits,rows,fixed=R.restore_seed(R.D,raw,C.pin(raw))
        self.assertEqual(f.root,C.BASE_TREE);self.assertEqual(f.count,192818);self.assertEqual(len(commits),664);self.assertEqual(len(rows),663);self.assertEqual(len(f.parts),2817)
        self.assertEqual(C.pin(body),seed['base']['raw_inventory']);self.assertTrue(fixed['seed/failure.stderr'].endswith(b'Finite observed inventory bound\n'))
    def test11_retained_seed_wrong_run_pin_offset_and_payload_refused(self):
        original=C.strict((R.D/'SEED.json').read_bytes())
        variants=[]
        bad=copy.deepcopy(original);bad['previous_run']['id']+=1;variants.append(bad)
        bad=copy.deepcopy(original);bad['base']['parts'][0]['offset']=1;variants.append(bad)
        bad=copy.deepcopy(original);bad['base']['compressed']['sha256']='0'*64;variants.append(bad)
        for v in variants:
            raw=C.encoded(v)
            with self.subTest(kind=v),self.assertRaises(ValueError):R.restore_seed(R.D,raw,C.pin(raw))
        with self.assertRaisesRegex(ValueError,'selected retained seed'):R.restore_seed(R.D,C.encoded(original),dict(bytes=0,git_blob='0'*40,sha256='0'*64))
    def test12_retained_control_tamper_symlink_and_traversal_refused(self):
        p=self.root/'safe';p.write_bytes(b'safe');identity=C.pin(b'safe')
        self.assertEqual(R.checked_file(self.root,'safe',identity),b'safe');p.write_bytes(b'tamper')
        with self.assertRaises(ValueError):R.checked_file(self.root,'safe',identity)
        q=self.root/'link';q.symlink_to(p)
        with self.assertRaises(ValueError):R.checked_file(self.root,'link',C.pin(b'tamper'))
        with self.assertRaises(ValueError):R.checked_file(self.root,'../safe',identity)
    def test13_gzip_full_inverse_bomb_trailing_and_truncation_refused(self):
        raw=b'exact retained bytes'*100;z=gzip.compress(raw,mtime=0);p=C.pin(raw)
        self.assertEqual(R.inflate_exact(z,p),raw)
        for wrong in (z+b'trailing',z+gzip.compress(b'second',mtime=0),z[:-1]):
            with self.assertRaises(ValueError):R.inflate_exact(wrong,p)
        for wrong in ({**p,'bytes':1},{**p,'bytes':True},{**p,'bytes':C.LIMITS['file_bytes']+1},{**p,'sha256':'0'*64}):
            with self.assertRaises(ValueError):R.inflate_exact(z,wrong)
    def test14_binary_delivery_parts_complete_inverse_and_limits(self):
        raw=bytes(range(256))*5000;d=C.Delivery(self.root/'parts');p=R.deliver_bytes(d,'raw',raw)
        joined=b''.join((d.root/x['path']).read_bytes() for x in p['parts']);self.assertEqual(joined,raw);self.assertEqual(p['whole'],C.pin(raw))
        self.assertTrue(all(x['bytes']<=C.LIMITS['pack_bytes'] for x in p['parts']))
        with patch.dict(C.LIMITS,dict(file_bytes=2)):
            with self.assertRaises(ValueError):R.deliver_bytes(C.Delivery(self.root/'small'),'raw',b'123')
    def test15_new_failure_preserves_complete_previous_checkpoint(self):
        initial,rows,commits=self.history();original=R.authenticated_diff
        def fail(source,before,after,cache):
            if after==rows[1]['sha']:raise ValueError('Owned failure after first checkpoint')
            return original(source,before,after,cache)
        with patch.object(R,'authenticated_diff',side_effect=fail),self.assertRaisesRegex(ValueError,'after first checkpoint'):self.collect(initial,rows,commits,batch=1)
        d=self.root/'evidence';r=C.strict((d/'checkpoints/0001.json').read_bytes())
        self.assertEqual(r['closed_range'],[1,1]);self.assertEqual(r['current']['tree'],rows[0]['tree']);self.assertTrue(r['all_changed_native_sides_verified'])
        self.assertFalse((d/'checkpoints/0002.json').exists());self.assertFalse((d/'receipt.json').exists())
    def test16_retained_commit_and_base_inventory_not_reacquired(self):
        initial,rows,commits=self.history();calls=[];kinds=[];g=C.git;b=C.batch_objects
        def git(root,args,data=None):calls.append(list(args));return g(root,args,data)
        def batch(root,ids,kind):kinds.append(kind);return b(root,ids,kind)
        with patch.object(C,'git',side_effect=git),patch.object(C,'batch_objects',side_effect=batch):r,d=self.collect(initial,rows,commits)
        listings=[x for x in calls if x[0]=='ls-tree'];self.assertEqual(len(listings),2);self.assertTrue(all(x[-1]==rows[-1]['sha'] for x in listings))
        self.assertTrue(kinds and all(x=='tree' for x in kinds));self.assertFalse(r['retained_commit_bodies_reacquired']);self.assertFalse(r['retained_base_inventory_reacquired'])
    def test17_mode_only_deep_change_and_empty_cone_removal(self):
        a=self.row(b'x');b={**a,'mode':'100755'};f=R.Forest.from_rows({'a/b/c/x':a});before=f.root
        op=dict(path='a/b/c/x',kind='M',before=a,after=b);f.apply([op]);self.assertEqual(f.root,C.NativeTree({'a/b/c/x':b}).ids[''])
        f.apply([op],True);self.assertEqual(f.root,before);f.apply([dict(path='a/b/c/x',kind='D',before=a,after=None)])
        self.assertEqual(f.count,0);self.assertEqual(f.root,C.object_id('tree',b''));self.assertEqual(set(f.parts),{''})
    def test18_stream_record_and_process_profile_bounds_literal(self):
        raw=b'100644 blob '+self.row()['git_blob'].encode()+b' 1\tx\0'
        with patch.dict(C.LIMITS,dict(git_stdout=2)):
            with self.assertRaises(ValueError):list(R.chunks(raw))
        with patch.dict(C.LIMITS,dict(pack_bytes=2)):
            with self.assertRaises(ValueError):list(R.chunks(raw))
        self.assertEqual(C.LIMITS['inventory_paths'],200000);self.assertEqual(C.LIMITS['file_bytes'],100663296)
        self.assertEqual((C.LIMITS['address_space'],C.LIMITS['cpu_seconds'],C.LIMITS['git_stdout']),(8589934592,600,67108864))
    def test19_retained_sources_and_metadata_mismatch_refused(self):
        self.assertEqual(C.pin((R.D/'antecedent/collect.py').read_bytes()),R.OLD)
        self.assertEqual(C.pin((R.D/'antecedent/test_collect.py').read_bytes())['git_blob'],'079c9ff70e54bf73da488f80e1da3cabd0185584')
        initial,rows,commits=self.history();commits[1]['tree']='f'*40
        with self.assertRaisesRegex(ValueError,'retained commit'):self.collect(initial,rows,commits)
    def test20_bounded_checkpoint_domain_and_wrong_start_refused(self):
        initial,rows,commits=self.history()
        for i,v in enumerate((0,26,True)):
            with self.assertRaisesRegex(ValueError,'checkpoint batch'):self.collect(initial,rows,commits,name='bad'+str(i),batch=v)
        wrong={**initial,'different':self.row()}
        with self.assertRaisesRegex(ValueError,'starting scope'):self.collect(wrong,rows,commits,name='wrong')
    def test21_aggregate_stream_bound_applies_before_each_transition(self):
        r=self.row();path='a/b/c/one';bound=max(R.row_stream_bytes(path,r))
        with patch.dict(C.LIMITS,dict(git_stdout=bound)):
            f=R.Forest.from_rows({path:r});before=f.root
            self.assertEqual(f.stream_bytes,list(R.row_stream_bytes(path,r)))
            with self.assertRaisesRegex(ValueError,'streams bounded throughout'):f.apply([dict(path='d/e/f/two',kind='A',before=None,after=r)])
            self.assertEqual(f.root,before);self.assertEqual(f.count,1)
            with self.assertRaisesRegex(ValueError,'streams retain original'):R.Forest.from_rows({path:r,'d/e/f/two':r})
    def test22_observed_target_parts_preserved_before_validation_refusal(self):
        plain=self.git('ls-tree','-r','-z','HEAD')[:-1];sized=self.git('ls-tree','-r','-z','-l','HEAD');d=C.Delivery(self.root/'observed')
        with patch.object(C,'git',side_effect=[plain,sized]),self.assertRaises(ValueError):R.complete_target(self.repo,'HEAD',self.base['tree'],d)
        m=C.strict((d.root/'target/observed-streams.json').read_bytes())
        self.assertEqual(m['status'],'OBSERVED_COMPLETE_STREAMS_PENDING_TYPED_ROOT_VALIDATION')
        for name,raw in [('plain',plain),('sized',sized)]:
            parts=m['raw_streams'][name]['parts'];self.assertEqual(b''.join((d.root/p['path']).read_bytes() for p in parts),raw)
        self.assertFalse((d.root/'target/manifest.json').exists())

if __name__=='__main__':unittest.main(verbosity=2)
