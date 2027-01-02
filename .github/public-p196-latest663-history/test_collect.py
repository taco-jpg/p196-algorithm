#!/usr/bin/env python3
"""Owned real-Git and refusal fixtures; no remote repository or Lean execution."""
import copy
import importlib.util
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

spec=importlib.util.spec_from_file_location('finite_collector',Path(__file__).with_name('collect.py'))
C=importlib.util.module_from_spec(spec); spec.loader.exec_module(C)

class FiniteNativeHistory(unittest.TestCase):
    def setUp(self):
        self.tmp=tempfile.TemporaryDirectory(prefix='p196-finite-history-fixture-')
        self.root=Path(self.tmp.name); self.repo=self.root/'source'; self.repo.mkdir()
        self.run_git('init','--quiet','-b','fixture')
        self.run_git('config','user.name','Finite fixture'); self.run_git('config','user.email','fixture@example.invalid')
        (self.repo/'keep.txt').write_text('literal\n'); self.commit('base')
    def tearDown(self): self.tmp.cleanup()
    def run_git(self,*args):
        p=subprocess.run(['git','-C',str(self.repo),*args],capture_output=True,check=True,timeout=30)
        return p.stdout
    def commit(self,message):
        self.run_git('add','-A'); self.run_git('commit','--quiet','-m',message)
        sha=self.run_git('rev-parse','HEAD').decode().strip(); raw=self.run_git('cat-file','commit',sha)
        return C.native_commit(sha,raw)
    def inventory(self):return C.parse_inventory(self.run_git('ls-tree','-r','-z','-l','HEAD'),True)
    def row(self,body=b'value\n',mode='100644'):
        return dict(mode=mode,type='blob',git_blob=C.object_id('blob',body),bytes=len(body))
    def metadata(self,base,rows):
        return C.encoded(dict(schema='p196.latest663.complete-compare-metadata.v1',base=base['sha'],target=rows[-1]['sha'],
                             total_commits=len(rows),commits=[{k:r[k] for k in ('sha','tree','parents')} for r in rows]))
    def test01_complete_real_history_forward_inverse_and_providers(self):
        base=C.native_commit(self.run_git('rev-parse','HEAD').decode().strip(),self.run_git('cat-file','commit','HEAD'))
        (self.repo/'a').mkdir(); (self.repo/'a'/'file.txt').write_text('v1\n'); first=self.commit('add')
        (self.repo/'a'/'file.txt').write_text('v2\n'); (self.repo/'a'/'mode.sh').write_text('exit 0\n'); os.chmod(self.repo/'a'/'mode.sh',0o755)
        second=self.commit('modify and add executable')
        (self.repo/'a'/'file.txt').unlink(); third=self.commit('delete')
        rows=C.metadata_rows(self.metadata(base,[first,second,third]),base['sha'],base['tree'],third['sha'],third['tree'],3)
        before=C.observe(self.repo); d=C.Delivery(self.root/'evidence')
        result=C.collect(self.repo,rows,base['sha'],base['tree'],third['sha'],third['tree'],d)
        self.assertEqual(C.observe(self.repo),before); self.assertEqual(result['operations'],{'A':2,'M':1,'D':1})
        self.assertEqual(result['path_versions'],3); self.assertEqual(result['native_commits'],4)
        self.assertTrue(result['all_forward_inverse_roots']); self.assertFalse(result['native_blob_bodies_acquired'])
        self.assertTrue(any(n.startswith('native-trees/') for n in d.outputs))
        self.assertTrue(any(n.startswith('raw-diffs/') for n in d.outputs))
        for name,pin in d.outputs.items():self.assertEqual(C.pin((d.root/name).read_bytes()),pin)
    def test02_file_directory_transition_and_inverse(self):
        a=self.row(b'a'); b=self.row(b'b')
        t=C.NativeTree({'x':a}); root=t.ids['']
        ops=[dict(path='x',kind='D',before=a,after=None),dict(path='x/y',kind='A',before=None,after=b)]
        t.apply(ops); after=t.ids['']; self.assertEqual(t.rows,{'x/y':b})
        t.apply(ops,True); self.assertEqual(t.ids[''],root); self.assertEqual(t.rows,{'x':a})
        t.apply(ops); self.assertEqual(t.ids[''],after)
    def test03_mode_only_change_is_real_M(self):
        original=self.inventory(); (self.repo/'keep.txt').chmod(0o755); latest=self.commit('mode')
        raw=self.run_git('diff-tree','--raw','-z','--no-renames','--no-commit-id','-r','--abbrev=40','HEAD^','HEAD')
        cache={r['git_blob']:r['bytes'] for r in original.values()}; ops=C.parse_diff(raw,cache)
        self.assertEqual(len(ops),1); self.assertEqual(ops[0]['kind'],'M')
        t=C.NativeTree(original); t.apply(ops); self.assertEqual(t.ids[''],latest['tree'])
    def test04_wrong_preimage_and_duplicate_operation_refused(self):
        a=self.row(); t=C.NativeTree({'x':a}); op=dict(path='x',kind='M',before={**a,'bytes':999},after=a)
        with self.assertRaisesRegex(ValueError,'preimage'):t.apply([op])
        op=dict(path='z',kind='A',before=None,after=a)
        with self.assertRaises(ValueError):t.apply([op,op])
    def test05_unsafe_and_duplicate_native_paths_refused(self):
        h=self.row()['git_blob'].encode()
        for path in (b'../x',b'/x',b'x//y',b'x/.git/y',b'x\\y',b'x\ny',b'x\xff'):
            with self.subTest(path=path),self.assertRaises((ValueError,UnicodeError)):
                C.parse_inventory(b'100644 blob '+h+b' 6\t'+path+b'\0',True)
        record=b'100644 blob '+h+b' 6\tx\0'
        with self.assertRaisesRegex(ValueError,'duplicate'):C.parse_inventory(record+record,True)
    def test06_symlink_submodule_and_incomplete_stream_refused(self):
        h=self.row()['git_blob'].encode()
        for header in (b'120000 blob ',b'160000 commit ',b'040000 tree '):
            with self.assertRaises(ValueError):C.parse_inventory(header+h+b' 6\tx\0',True)
        with self.assertRaisesRegex(ValueError,'NUL'):C.parse_inventory(b'100644 blob '+h+b' 6\tx',True)
    def test07_raw_diff_shape_and_false_addition_refused(self):
        a=self.row(); h=a['git_blob'].encode(); z=b'0'*40
        for raw in (b':100644 100644 '+h+b' '+h+b' R100\tx\0',
                    b':100644 100644 '+h+b' '+h+b' A\0x\0',
                    b':000000 100644 '+h+b' '+h+b' A\0x\0',
                    b':000000 100644 '+z+b' '+h+b' A\0x'):
            with self.assertRaises(ValueError):C.parse_diff(raw,{a['git_blob']:a['bytes']})
    def test08_complete_native_commit_not_shallow_parent_view(self):
        sha=self.run_git('rev-parse','HEAD').decode().strip(); raw=self.run_git('cat-file','commit','HEAD')
        self.assertEqual(C.native_commit(sha,raw)['parents'],[])
        with self.assertRaisesRegex(ValueError,'identity'):C.native_commit(sha,raw+b'x')
        bad=b'tree '+b'a'*40+b'\ntree '+b'b'*40+b'\n\nx\n'
        with self.assertRaises(ValueError):C.native_commit(C.object_id('commit',bad),bad)
    def test09_finite_metadata_count_chain_merge_and_endpoint_refused(self):
        base=C.native_commit(self.run_git('rev-parse','HEAD').decode().strip(),self.run_git('cat-file','commit','HEAD'))
        (self.repo/'x').write_text('x'); child=self.commit('child'); raw=self.metadata(base,[child])
        self.assertEqual(len(C.metadata_rows(raw,base['sha'],base['tree'],child['sha'],child['tree'],1)),1)
        for change in ('count','parent','merge','endpoint'):
            value=C.strict(raw)
            if change=='count':value['total_commits']=2
            if change=='parent':value['commits'][0]['parents']=['f'*40]
            if change=='merge':value['commits'][0]['parents'].append('f'*40)
            if change=='endpoint':value['commits'][0]['tree']='f'*40
            with self.subTest(change=change),self.assertRaises(ValueError):
                C.metadata_rows(C.encoded(value),base['sha'],base['tree'],child['sha'],child['tree'],1)
    def test10_wrong_endpoint_tree_refused(self):
        d=C.Delivery(self.root/'evidence')
        with self.assertRaisesRegex(ValueError,'root'):
            C.complete_inventory(self.repo,'HEAD','f'*40,'wrong',d)
    def test11_native_object_truncation_and_wrong_kind_refused(self):
        sha=self.run_git('rev-parse','HEAD').decode().strip(); raw=self.run_git('cat-file','commit','HEAD')
        for wire in (sha.encode()+b' commit '+str(len(raw)).encode()+b'\n'+raw,
                     sha.encode()+b' tree '+str(len(raw)).encode()+b'\n'+raw+b'\n'):
            with patch.object(C,'git',return_value=wire),self.assertRaises(ValueError):C.batch_objects(self.repo,[sha],'commit')
    def test12_complete_evidence_size_file_and_count_limits(self):
        d=C.Delivery(self.root/'evidence')
        with patch.dict(C.LIMITS,dict(file_bytes=4,evidence_bytes=6,evidence_files=2)):
            d.write('a',b'1234')
            with self.assertRaises(ValueError):d.write('oversize',b'12345')
            with self.assertRaises(ValueError):d.write('total',b'123')
            d.write('b',b'12')
            with self.assertRaises(ValueError):d.write('c',b'')
            with self.assertRaises(ValueError):d.write('a',b'')
    def test13_dirty_source_rejected_and_refs_literal(self):
        before=C.observe(self.repo); (self.repo/'extra').write_text('x')
        with self.assertRaisesRegex(ValueError,'Clean'):C.observe(self.repo)
        (self.repo/'extra').unlink(); self.assertEqual(C.observe(self.repo),before)
    def test14_duplicate_nonfinite_json_and_inventory_collision_refused(self):
        for raw in (b'{"a":1,"a":2}',b'{"a":NaN}'):
            with self.assertRaises(ValueError):C.strict(raw)
        with self.assertRaisesRegex(ValueError,'collision'):C.NativeTree({'a':self.row(),'a/b':self.row()})
    def test15_exact_repository_metadata_shape(self):
        path=Path(__file__).with_name('metadata.json')
        rows=C.metadata_rows(path.read_bytes(),C.BASE,C.BASE_TREE,C.TARGET,C.TARGET_TREE,C.COMMITS)
        self.assertEqual(len(rows),663); self.assertEqual(rows[-1]['sha'],C.TARGET)
    def test16_empty_diff_and_local_complete_pack_inverse(self):
        self.assertEqual(C.parse_diff(b'',{}),[])
        d=C.Delivery(self.root/'evidence'); rows=[dict(i=i,value='x'*40) for i in range(10)]
        with patch.dict(C.LIMITS,dict(pack_bytes=150)):
            parts=d.packs('rows',rows)
        restored=[]
        for part in parts:restored.extend(C.strict(line) for line in (d.root/part['path']).read_bytes().splitlines())
        self.assertEqual(restored,rows); self.assertGreater(len(parts),1)

if __name__=='__main__':unittest.main(verbosity=2)
