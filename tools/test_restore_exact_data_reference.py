import hashlib,json,tempfile,unittest
from pathlib import Path
import restore_exact_data_reference as m
class Tests(unittest.TestCase):
    def setUp(self):
        self.tmp=tempfile.TemporaryDirectory();self.addCleanup(self.tmp.cleanup);self.p=Path(self.tmp.name);self.root=self.p/'repo';self.root.mkdir();self.raw=b'old exact output\r\n';(self.root/'canonical').write_bytes(self.raw)
        self.doc={'alias':'alias','canonical':'canonical','source_commit':'1'*40,'git_blob':m.blob(self.raw),'sha256':hashlib.sha256(self.raw).hexdigest(),'bytes':len(self.raw),'mode':'100644'};self.write()
    def write(self): (self.root/'alias').write_bytes(m.PREFIX+json.dumps(self.doc).encode()+b'\n')
    def test_read_restore(self):
        self.assertEqual(m.decode(self.root,'alias')[1],self.raw);m.restore(self.root,'alias',self.p/'restored');self.assertEqual((self.p/'restored').read_bytes(),self.raw)
    def test_changed_source(self):
        (self.root/'canonical').write_bytes(b'bad');self.assertRaises(ValueError,m.decode,self.root,'alias')
    def test_path_escape(self):
        self.doc['canonical']='../bad';self.write();self.assertRaises(ValueError,m.decode,self.root,'alias')
    def test_wrong_alias(self):
        self.doc['alias']='other';self.write();self.assertRaises(ValueError,m.decode,self.root,'alias')
    def test_no_overwrite(self): self.assertRaises(ValueError,m.restore,self.root,'alias',self.root/'new')
    def test_mode_tamper(self):
        self.doc['mode']='100755';self.write();self.assertRaises(ValueError,m.decode,self.root,'alias')
if __name__=='__main__':unittest.main()
