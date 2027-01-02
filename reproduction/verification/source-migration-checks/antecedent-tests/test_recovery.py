#!/usr/bin/env python3
"""Small real-file/stream refusal cases; no original endpoint or archive extraction."""
import base64
import copy
import gzip
import hashlib
import importlib.util
import io
import json
from pathlib import Path
import tempfile
import unittest
import zlib

ROOT=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location("tail624_reader",ROOT/"recover_archive.py")
R=importlib.util.module_from_spec(spec);spec.loader.exec_module(R)

def part(decoded, raw=None, index=0, start=0):
    if raw is None:raw=base64.b64encode(decoded)+b"\n"
    return {"index":index,"path":"archive-parts/part-%03d.b64"%index,
            "compressed_start":start,"compressed_end":start+len(decoded),
            "compressed_bytes":len(decoded),"compressed_sha256":hashlib.sha256(decoded).hexdigest(),
            "carrier":R.identity(raw)},raw

class Cases(unittest.TestCase):
    def test01_exact_selected_manifest(self):
        m=R.load_manifest(ROOT/"MANIFEST.json")
        self.assertEqual(len(m["parts"]),60)
        self.assertEqual(m["totals"]["original_bytes"],419580692)
    def test02_manifest_duplicate_keys_refused(self):
        with self.assertRaisesRegex(R.Refusal,"Duplicate"):R.strict_json(b'{"x":1,"x":2}')
    def test03_manifest_trailing_content_refused(self):
        with self.assertRaisesRegex(R.Refusal,"Complete strict"):R.strict_json(b'{"x":1} {}')
    def test04_manifest_nonfinite_refused(self):
        with self.assertRaisesRegex(R.Refusal,"Non-finite"):R.strict_json(b'{"x":NaN}')
    def test05_exact_carrier_roundtrip(self):
        p,raw=part(bytes(range(256))*31)
        self.assertEqual(R.decode_carrier(raw,p),bytes(range(256))*31)
    def test06_changed_carrier_refused(self):
        p,raw=part(b"abc")
        with self.assertRaisesRegex(R.Refusal,"Whole carrier"):R.decode_carrier(b"YWJk\n",p)
    def test07_missing_final_lf_refused(self):
        p,raw=part(b"abc",b"YWJj")
        with self.assertRaisesRegex(R.Refusal,"final LF"):R.decode_carrier(raw,p)
    def test08_extra_final_lf_refused(self):
        p,raw=part(b"abc",b"YWJj\n\n")
        with self.assertRaisesRegex(R.Refusal,"final LF"):R.decode_carrier(raw,p)
    def test09_base64_whitespace_refused(self):
        p,raw=part(b"abc",b"YW J\n")
        with self.assertRaisesRegex(R.Refusal,"Strict base64"):R.decode_carrier(raw,p)
    def test10_base64_pad_bits_refused(self):
        p,raw=part(b"f",b"Zh==\n")
        with self.assertRaisesRegex(R.Refusal,"Canonical"):R.decode_carrier(raw,p)
    def test11_decoded_identity_refused(self):
        p,raw=part(b"abc");p["compressed_sha256"]="0"*64
        with self.assertRaisesRegex(R.Refusal,"decoded part identity"):R.decode_carrier(raw,p)
    def test12_part_order_refused(self):
        p0,_=part(b"abc");p1,_=part(b"def",index=1,start=3)
        with self.assertRaisesRegex(R.Refusal,"indices"):R.validate_parts([p1,p0],6,2,10)
    def test13_part_gap_refused(self):
        p0,_=part(b"abc");p1,_=part(b"def",index=1,start=4)
        with self.assertRaisesRegex(R.Refusal,"Gap-free"):R.validate_parts([p0,p1],7,2,10)
    def test14_part_path_refused(self):
        p,_=part(b"abc");p["path"]="../part-000.b64"
        with self.assertRaisesRegex(R.Refusal,"safe part path"):R.validate_parts([p],3,1,5)
    def test15_real_single_gzip_roundtrip(self):
        raw=bytes(range(256))*8193;compressed=gzip.compress(raw,mtime=0);out=io.BytesIO()
        gp,zp=R.stream_single_gzip(io.BytesIO(compressed),out,R.identity(compressed),R.identity(raw))
        self.assertEqual(out.getvalue(),raw);self.assertEqual(gp,R.identity(compressed));self.assertEqual(zp,R.identity(raw))
    def test16_truncated_gzip_refused(self):
        raw=b"fixed stream"*100;compressed=gzip.compress(raw,mtime=0)[:-3]
        with self.assertRaisesRegex(R.Refusal,"Truncated"):
            R.stream_single_gzip(io.BytesIO(compressed),io.BytesIO(),R.identity(compressed),R.identity(raw))
    def test17_extra_gzip_member_refused(self):
        raw=b"one";compressed=gzip.compress(raw,mtime=0)+gzip.compress(b"two",mtime=0)
        with self.assertRaisesRegex(R.Refusal,"Extra gzip"):
            R.stream_single_gzip(io.BytesIO(compressed),io.BytesIO(),R.identity(compressed),R.identity(raw))
    def test18_trailing_data_refused(self):
        raw=b"one";compressed=gzip.compress(raw,mtime=0)+b"trailer"
        with self.assertRaisesRegex(R.Refusal,"Extra gzip"):
            R.stream_single_gzip(io.BytesIO(compressed),io.BytesIO(),R.identity(compressed),R.identity(raw))
    def test19_corrupt_crc_refused(self):
        raw=b"crc";compressed=bytearray(gzip.compress(raw,mtime=0));compressed[-8]^=1;compressed=bytes(compressed)
        with self.assertRaises(zlib.error):
            R.stream_single_gzip(io.BytesIO(compressed),io.BytesIO(),R.identity(compressed),R.identity(raw))
    def test20_size_overrun_precedes_write(self):
        raw=b"x"*100000;compressed=gzip.compress(raw,mtime=0);out=io.BytesIO()
        with self.assertRaisesRegex(R.Refusal,"overrun"):
            R.stream_single_gzip(io.BytesIO(compressed),out,R.identity(compressed),R.identity(b"xx"))
        self.assertEqual(out.getvalue(),b"")
    def test21_whole_zip_identity_refused(self):
        raw=b"identity";compressed=gzip.compress(raw,mtime=0);wrong=R.identity(raw);wrong["sha256"]="0"*64
        with self.assertRaisesRegex(R.Refusal,"whole-file identity"):
            R.stream_single_gzip(io.BytesIO(compressed),io.BytesIO(),R.identity(compressed),wrong)
    def test22_real_file_symlink_refused(self):
        with tempfile.TemporaryDirectory() as d:
            p=Path(d);(p/"real").write_bytes(b"abc");(p/"link").symlink_to("real")
            with self.assertRaises(OSError):R.stable_read(p/"link",3)
    def test23_real_file_physical_bound(self):
        with tempfile.TemporaryDirectory() as d:
            p=Path(d)/"large";p.write_bytes(b"abcd")
            with self.assertRaisesRegex(R.Refusal,"Physical"):R.stable_read(p,3)
    def test24_publication_never_overwrites(self):
        with tempfile.TemporaryDirectory() as d:
            p=Path(d);(p/"temp").write_bytes(b"new");(p/"final").write_bytes(b"old")
            with self.assertRaises(FileExistsError):R.publish_verified(p/"temp",p/"final")
            self.assertEqual((p/"temp").read_bytes(),b"new");self.assertEqual((p/"final").read_bytes(),b"old")
    def test25_existing_output_refused_before_carrier_read(self):
        with tempfile.TemporaryDirectory() as d:
            p=Path(d);parts=p/"archive-parts";parts.mkdir()
            for i in range(60):(parts/("part-%03d.b64"%i)).touch()
            out=p/"output";out.mkdir();(out/"sentinel").write_bytes(b"old")
            with self.assertRaisesRegex(R.Refusal,"overwrite refused"):R.recover(ROOT/"MANIFEST.json",p,out)
            self.assertEqual(list(out.iterdir()),[out/"sentinel"])
            self.assertEqual((out/"sentinel").read_bytes(),b"old")
    def test26_extra_part_refused_before_output_creation(self):
        with tempfile.TemporaryDirectory() as d:
            p=Path(d);parts=p/"archive-parts";parts.mkdir()
            for i in range(60):(parts/("part-%03d.b64"%i)).touch()
            (parts/"extra").touch();out=p/"output"
            with self.assertRaisesRegex(R.Refusal,"only60"):R.recover(ROOT/"MANIFEST.json",p,out)
            self.assertFalse(out.exists())
    def test27_real_file_whole_readback(self):
        with tempfile.TemporaryDirectory() as d:
            p=Path(d)/"whole";raw=b"whole proof of bytes";p.write_bytes(raw)
            self.assertEqual(R.verify_file(p,R.identity(raw)),R.identity(raw))
    def test28_second_chunk_after_eof_refused(self):
        raw=b"member";first=gzip.compress(raw,mtime=0)
        class TwoReads:
            def __init__(self):self.parts=iter([first,b"later",b""])
            def read(self,n):return next(self.parts)
        with self.assertRaisesRegex(R.Refusal,"Trailing bytes"):
            R.stream_single_gzip(TwoReads(),io.BytesIO(),R.identity(first+b"later"),R.identity(raw))

if __name__=="__main__":
    suite=unittest.defaultTestLoader.loadTestsFromTestCase(Cases)
    result=unittest.TextTestRunner(verbosity=2).run(suite)
    report={"schema":"p196.tail624.offline-recovery-refusal-cases.v1","status":"PASS" if result.wasSuccessful() else "FAIL",
            "cases":suite.countTestCases(),"executed":result.testsRun,"failures":len(result.failures),"errors":len(result.errors),
            "skipped":len(result.skipped),"methods":sorted(name for name in dir(Cases) if name.startswith("test")),
            "reader":R.identity((ROOT/"recover_archive.py").read_bytes()),"tests":R.identity(Path(__file__).read_bytes()),
            "manifest":R.MANIFEST_PIN,"original_endpoint_requests":0,"archive_extraction":False,
            "scope":"Real local file and gzip/base64 fixtures plus the fixed whole manifest; no full original archive execution in this case suite."}
    (ROOT/"CASES.json").write_text(json.dumps(report,sort_keys=True,indent=2)+"\n")
    raise SystemExit(0 if result.wasSuccessful() else 1)
