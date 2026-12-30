#!/usr/bin/env python3
"""Synthetic contracts for ordinary compressed archive leaves."""
import bz2
import contextlib
import gzip
import hashlib
import io
import json
import lzma
from pathlib import Path
import random
import tempfile
import unittest
from unittest import mock
import zipfile

import research_catalog as catalog


CODECS = {
    'gz': lambda data: gzip.compress(data, mtime=0),
    'bz2': lambda data: bz2.compress(data, compresslevel=1),
    'xz': lambda data: lzma.compress(data, preset=0),
}


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def damaged_checksum(payload, codec):
    damaged = bytearray(payload)
    damaged[{'gz': -8, 'bz2': -5, 'xz': -12}[codec]] ^= 0x80
    return bytes(damaged)


class CompressedLeafTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)

    def scan(self, payload, codec, *, name='data/table.tsv', hashes=None):
        path = name + '.' + codec
        target = self.root / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(payload)
        with mock.patch.object(catalog, 'ROOT', self.root), contextlib.redirect_stdout(io.StringIO()):
            return catalog.scan_archives([path], {} if hashes is None else hashes)

    def assert_leaf(self, payload, codec, content):
        digest = sha256(content)
        owners = ['calculation/example.tsv', 'results/example.tsv']
        rows = self.scan(payload, codec, hashes={digest: owners})
        path = 'data/table.tsv.' + codec
        self.assertEqual(rows, [{
            'archive': path, 'archive_sha256': sha256(payload),
            'container': path, 'member': 'table.tsv', 'occurrence': 1,
            'member_id': json.dumps([path, 1], ensure_ascii=False, separators=(',', ':')),
            'entry_type': 'file', 'bytes': len(content), 'sha256': digest,
            'kind': 'archive-material', 'link_target': '', 'imports': '',
            'identical_active_files': ';'.join(owners),
            'verification': 'frozen release; outside active lake build',
        }])

    def test_valid_rows_include_exact_identity_hash_size_and_status(self):
        body = b'row\tvalue\n' + bytes(range(256)) * 23
        for codec, compress in CODECS.items():
            with self.subTest(codec=codec):
                self.assert_leaf(compress(body), codec, body)

    def test_concatenated_empty_and_large_members_preserve_output_order(self):
        bodies = [b'', b'first\n', b'0123456789abcdef' * 150000, b'', b'last\n']
        for codec, compress in CODECS.items():
            with self.subTest(codec=codec):
                self.assert_leaf(b''.join(compress(body) for body in bodies), codec, b''.join(bodies))

    def test_valid_empty_streams_and_historical_zero_input_policy(self):
        for codec, compress in CODECS.items():
            with self.subTest(codec=codec):
                self.assert_leaf(compress(b''), codec, b'')
        for codec in ('gz', 'bz2'):
            with self.subTest(zero_input=codec):
                self.assert_leaf(b'', codec, b'')
        with self.assertRaisesRegex(ValueError, 'Cannot completely inventory archive'):
            self.scan(b'', 'xz')

    def test_corrupt_first_or_later_members_never_produce_a_partial_row(self):
        class NoRowLookup:
            def get(self, *_args):
                raise AssertionError('An archive row was assembled before complete stream validation')
        for codec, compress in CODECS.items():
            for body in (b'second', b'large second member\n' * 90000):
                corrupt = damaged_checksum(compress(body), codec)
                for payload in (corrupt, compress(b'first') + corrupt):
                    with self.subTest(codec=codec, body_size=len(body), first_only=payload == corrupt):
                        with self.assertRaisesRegex(ValueError, 'Cannot completely inventory archive'):
                            self.scan(payload, codec, hashes=NoRowLookup())

    def test_truncated_first_or_later_members_fail(self):
        for codec, compress in CODECS.items():
            stream = compress(b'complete content' * 100)
            for cut in (1, 3, 8):
                for prefix in (b'', compress(b'first')):
                    with self.subTest(codec=codec, cut=cut, later=bool(prefix)):
                        with self.assertRaises(ValueError):
                            self.scan(prefix + stream[:-cut], codec)

    def test_arbitrary_trailing_junk_and_partial_headers_fail(self):
        for codec, compress in CODECS.items():
            stream = compress(b'content')
            for junk in (b'garbage', b'\xff', stream[:2]):
                with self.subTest(codec=codec, junk=junk):
                    with self.assertRaises(ValueError):
                        self.scan(stream + junk, codec)

    def test_gzip_retains_existing_zero_padding_compatibility(self):
        first, last = CODECS['gz'](b'first'), CODECS['gz'](b'last')
        for count in (1, 3, 4, 9):
            padding = b'\0' * count
            with self.subTest(count=count):
                self.assert_leaf(first + padding, 'gz', b'first')
                self.assert_leaf(first + padding + last + padding, 'gz', b'firstlast')
        with self.assertRaises(ValueError):
            self.scan(b'\0' + first, 'gz')

    def test_bzip2_rejects_extra_zero_bytes(self):
        stream = CODECS['bz2'](b'content')
        for count in (1, 4, 8):
            with self.subTest(count=count):
                with self.assertRaises(ValueError):
                    self.scan(stream + b'\0' * count, 'bz2')

    def test_xz_format_padding_after_and_between_streams(self):
        first, last = CODECS['xz'](b'first'), CODECS['xz'](b'last')
        for count in (0, 4, 8, 64):
            padding = b'\0' * count
            with self.subTest(count=count):
                self.assert_leaf(first + padding, 'xz', b'first')
                self.assert_leaf(first + padding + last + padding, 'xz', b'firstlast')

    def test_xz_invalid_padding_and_padding_before_first_stream_fail(self):
        first, last = CODECS['xz'](b'first'), CODECS['xz'](b'last')
        for count in (1, 2, 3, 5, 6, 7):
            for suffix in (b'', last):
                with self.subTest(count=count, later=bool(suffix)):
                    with self.assertRaises(ValueError):
                        self.scan(first + b'\0' * count + suffix, 'xz')
        for payload in (b'\0' * 4, b'\0' * 4 + first, first + b'\0' * 4 + b'junk'):
            with self.subTest(payload_size=len(payload)):
                with self.assertRaises(ValueError):
                    self.scan(payload, 'xz')

    def test_lzma_alone_auto_detection_remains_available_without_xz_padding(self):
        compress = lambda body: lzma.compress(body, format=lzma.FORMAT_ALONE, preset=0)
        first, last = compress(b'first'), compress(b'last')
        self.assert_leaf(first, 'xz', b'first')
        self.assert_leaf(first + last, 'xz', b'firstlast')
        self.assert_leaf(CODECS['xz'](b'xz') + first, 'xz', b'xzfirst')
        with self.assertRaises(ValueError):
            self.scan(first + b'\0' * 4, 'xz')

    def test_lean_and_nested_archive_branches_keep_content_decompression(self):
        lean = b'import Std\ndef fixture := 196\n'
        stream = io.BytesIO()
        with zipfile.ZipFile(stream, 'w') as archive:
            archive.writestr('example.txt', b'content')
        for codec, compress in CODECS.items():
            with self.subTest(codec=codec):
                with mock.patch.object(catalog, 'compressed_leaf_stats', side_effect=AssertionError('Content branch changed')):
                    rows = self.scan(compress(lean), codec, name='proofs/Fixture.lean')
                    self.assertEqual(rows[0]['imports'], 'Std')
                    self.assertEqual(rows[0]['kind'], 'lean-source')
                    self.assertEqual(rows[0]['sha256'], sha256(lean))
                    rows = self.scan(compress(stream.getvalue()), codec, name='archives/Fixture.zip')
                    self.assertEqual(len(rows), 2)
                    self.assertEqual({row['member'] for row in rows}, {'Fixture.zip', 'example.txt'})

    def test_all_ordinary_output_and_decoder_input_requests_are_bounded(self):
        limit = catalog.ARCHIVE_READ_CHUNK_BYTES
        body = random.Random(196).randbytes(2 * limit + 257)
        for codec, compress in CODECS.items():
            payload = compress(body)
            requests = []
            with self.subTest(codec=codec), contextlib.ExitStack() as stack:
                for module in (gzip, bz2, lzma):
                    stack.enter_context(mock.patch.object(module, 'decompress', side_effect=AssertionError('Whole-output decompression')))
                if codec == 'gz':
                    original_open = gzip.open
                    test = self
                    class Reader:
                        def __init__(self, *args, **kwargs):
                            self.stream = original_open(*args, **kwargs)
                        def __enter__(self):
                            return self
                        def __exit__(self, *args):
                            return self.stream.__exit__(*args)
                        def read(self, size=-1):
                            test.assertGreater(size, 0)
                            test.assertLessEqual(size, limit)
                            requests.append(size)
                            return self.stream.read(size)
                    stack.enter_context(mock.patch.object(gzip, 'open', Reader))
                else:
                    module, name = (bz2, 'BZ2Decompressor') if codec == 'bz2' else (lzma, 'LZMADecompressor')
                    original_decoder = getattr(module, name)
                    test = self
                    class Decoder:
                        def __init__(self, *args, **kwargs):
                            self.decoder = original_decoder(*args, **kwargs)
                        def __getattr__(self, name):
                            return getattr(self.decoder, name)
                        def decompress(self, data, max_length=-1):
                            test.assertLessEqual(len(data), limit)
                            test.assertGreater(max_length, 0)
                            test.assertLessEqual(max_length, limit)
                            requests.append(max_length)
                            return self.decoder.decompress(data, max_length=max_length)
                    stack.enter_context(mock.patch.object(module, name, Decoder))
                self.assert_leaf(payload, codec, body)
                self.assertGreater(len(requests), 2)


if __name__ == '__main__':
    unittest.main()
