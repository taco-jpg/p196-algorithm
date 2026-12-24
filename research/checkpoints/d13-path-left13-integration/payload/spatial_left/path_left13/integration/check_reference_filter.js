'use strict';
// Reuse the255 already saved exact native/Python fixtures; no new enumeration.
const fs=require('fs'),path=require('path'),zlib=require('zlib'),crypto=require('crypto'),assert=require('assert/strict');
const filter=require('./path_filter.js').filter;
const root=path.join(__dirname,'../control_0001'),hash=x=>crypto.createHash('sha256').update(x).digest('hex');
const fixturesBytes=zlib.gunzipSync(fs.readFileSync(path.join(root,'fixtures.json.gz')));
const nativeBytes=zlib.gunzipSync(fs.readFileSync(path.join(root,'native.jsonl.gz')));
const fixtures=JSON.parse(fixturesBytes),expected=nativeBytes.toString().trim().split('\n');
const old=JSON.parse(fs.readFileSync(path.join(root,'receipt.json')));
assert.equal(old.status,'EXACT_NATIVE_PYTHON_PATH_SUPPORT_CONTROL_PASS');
assert.equal(fixtures.length,255);assert.equal(expected.length,255);
const sha=p=>hash(fs.readFileSync(p));
assert.equal(sha(path.join(root,'receipt.json')),'508105e81ac907f088c4dc80429de6b9cb01a489a8fbae2b73436a1f8cb9426e');
const textFixture=fs.readFileSync(path.join(root,'fixtures.txt'));
assert.equal(hash(textFixture),old.fixtures_sha256);
const numbers=[fixtures.length];
for(const f of fixtures)numbers.push(f.cells.length,...f.left,...f.right,...f.high_left,...f.low_head,...f.cells.flat());
assert.deepEqual(numbers,textFixture.toString().trim().split(/\s+/).map(Number));
const start=process.hrtime.bigint();let nonempty=0,empty=0;
for(let i=0;i<fixtures.length;i++){
 const f=fixtures[i],r=filter(f.cells,f.left,f.right,f.high_left,f.low_head,true);
 const actual=r.ok?{ok:true,cells:r.cells,left:r.left,right:r.right,
  left_supported:Number(r.leftSupported),right_supported:Number(r.rightSupported),
  forward:r.forward.map(Number),backward:r.backward.map(Number),row_indices:r.rowIndices}:{ok:false};
 assert.deepEqual(actual,JSON.parse(expected[i]),f.label);if(r.ok)nonempty++;else empty++;
}
const record={status:'REFERENCE_FILTER_MATCHES_ALL255_SAVED_EXACT_CASES',cases:255,nonempty,empty,
 reference_source_sha256:sha(path.join(__dirname,'path_filter.js')),control_source_sha256:sha(__filename),
 original_control_receipt_sha256:sha(path.join(root,'receipt.json')),
 fixtures_uncompressed_sha256:hash(fixturesBytes),native_expected_uncompressed_sha256:hash(nativeBytes),
 fixtures_gzip_sha256:sha(path.join(root,'fixtures.json.gz')),native_expected_gzip_sha256:sha(path.join(root,'native.jsonl.gz')),
 original_fixture_binding:old.fixtures_sha256,original_native_binding:old.native_result_sha256,
 fixtures_numerical_identity_to_original_text:true,
 wall_seconds:Number(process.hrtime.bigint()-start)/1e9,max_rss_kib:process.resourceUsage().maxRSS,
 new_search_decisions:0,production_modified:false};
assert.equal(record.native_expected_uncompressed_sha256,old.native_result_sha256);
console.log(JSON.stringify(record));
