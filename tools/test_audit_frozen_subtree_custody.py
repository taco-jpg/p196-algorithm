import json,subprocess,tempfile,unittest
from pathlib import Path
import audit_frozen_subtree_custody as m
import git_evidence_reuse as e
class Tests(unittest.TestCase):
    def setUp(self):
        t=tempfile.TemporaryDirectory();self.addCleanup(t.cleanup);self.r=Path(t.name)
        self.git('init','-q');self.git('config','user.name','Fixture');self.git('config','user.email','fixture@example.invalid')
        (self.r/'frozen').mkdir();(self.r/'frozen/a').write_bytes(b'a');(self.r/'frozen/b').write_bytes(b'b');(self.r/'status').write_text('closed')
        self.git('add','.');self.git('commit','-qm','fixture');self.commit=self.git('rev-parse','HEAD').decode().strip();self.git('tag','frozen');self.tag='refs/tags/frozen'
        tree,sha,records=m.metadata(self.r,self.commit,'frozen');entries=[]
        for p,(mode,b) in records.items():
            ident=m.identity((self.r/p).read_bytes());entries.append({'path':p,'source_path':p,'mode':mode,'role':'retained',**ident})
        self.manifest={'schema':e.SCHEMA,'repository':e.REPOSITORY,'source_ref':self.tag,'source_commit':self.commit,'command':'fixture','toolchain':'fixture','entries':entries};self.write()
        self.value={'schema':m.SCHEMA,'repository':e.REPOSITORY,'source_ref':self.tag,'source_commit':self.commit,'payload_manifest':{'path':'payload.json',**m.identity((self.r/'payload.json').read_bytes())},'subtrees':[{'root':'frozen','tree':tree,'paths':len(records),'inventory_sha256':sha,'closure_receipts':[{'path':'status',**m.identity((self.r/'status').read_bytes())}]}]}
        self.git('rm','-qr','frozen')
    def git(self,*a):return subprocess.check_output(['git','-C',str(self.r),*a])
    def write(self):(self.r/'payload.json').write_text(json.dumps(self.manifest))
    def test_whole(self):self.assertEqual(m.verify(self.r,self.value)[0]['paths'],2)
    def test_omission(self):
        self.manifest['entries'].pop();self.write();self.value['payload_manifest']={'path':'payload.json',**m.identity((self.r/'payload.json').read_bytes())};self.assertRaises(ValueError,m.verify,self.r,self.value)
    def test_extra_nonoriginal_source(self):
        self.manifest['entries'].append({**self.manifest['entries'][0],'path':'frozen/extra'});self.write();self.value['payload_manifest']={'path':'payload.json',**m.identity((self.r/'payload.json').read_bytes())};self.assertRaises(ValueError,m.verify,self.r,self.value)
    def test_extra_live_tracked_path(self):
        (self.r/'frozen').mkdir();(self.r/'frozen/new').write_bytes(b'new');self.git('add','frozen/new');self.assertRaises(ValueError,m.verify,self.r,self.value)
    def test_changed_tree(self):self.value['subtrees'][0]['paths']=1;self.assertRaises(ValueError,m.verify,self.r,self.value)
    def test_changed_receipt(self):(self.r/'status').write_text('changed');self.assertRaises(ValueError,m.verify,self.r,self.value)
    def test_live_path(self):(self.r/'frozen').mkdir();(self.r/'frozen/a').write_bytes(b'a');self.assertRaises(ValueError,m.verify,self.r,self.value)
if __name__=='__main__':unittest.main()
