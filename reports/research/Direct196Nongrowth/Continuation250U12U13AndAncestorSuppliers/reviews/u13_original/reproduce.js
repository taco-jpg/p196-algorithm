const fs=require('fs'),path=require('path'),crypto=require('crypto'),zlib=require('zlib'),vm=require('vm');
const root=__dirname;
function pin(b){if(typeof b==='string')b=Buffer.from(b);return {bytes:b.length,sha256:crypto.createHash('sha256').update(b).digest('hex'),git_blob:crypto.createHash('sha1').update(Buffer.from('blob '+b.length+'\0')).update(b).digest('hex')};}
function requirePin(b,p,label){const a=pin(b);if(a.bytes!==p.bytes||a.sha256!==p.sha256||a.git_blob!==p.git_blob)throw Error(label+' byte identity differs');return a;}
const manifest=JSON.parse(fs.readFileSync(path.join(root,'INPUTS_MANIFEST.json'),'utf8'));
let b64;
const whole=path.join(root,'INPUTS.json.gz.b64');
if(fs.existsSync(whole)){b64=fs.readFileSync(whole);}else{b64=Buffer.concat(manifest.parts.map(p=>{const b=fs.readFileSync(path.join(root,'INPUTS.json.gz.b64.part'+p.index));requirePin(b,p,'input part '+p.index);return b;}));}
requirePin(b64,manifest.joined_base64,'joined input base64');
const gz=Buffer.from(b64.toString('ascii'),'base64');requirePin(gz,manifest.gzip,'compressed input');
const raw=zlib.gunzipSync(gz);requirePin(raw,manifest.uncompressed_input,'complete input');
const code=fs.readFileSync(path.join(root,'review_original.js'),'utf8');
requirePin(code,{"bytes":33421,"sha256":"33bb85ef1e1299379da732790f7299b30ccb55a9ab2bc8fb6de62f5d792fda7c","git_blob":"f921bc2e4586f26d2c21f23462ae93f4514addba","genuine_created":true,"full_readback":true},'checker');
const expected=fs.readFileSync(path.join(root,'ORIGINAL_REVIEW.json'),'utf8');
requirePin(expected,{"bytes":49577,"sha256":"0eae98c7e1f212456fe0af22bcad4a8f0ea9cf3f3ddc6334a053053607278951","git_blob":"14d11ba61ee00e9d0925c92e56ba090453bcd74f","genuine_created":true,"full_readback":true},'original report');
const f=vm.runInNewContext(code,{}, {timeout:10000}),report=f(JSON.parse(raw.toString('utf8'))),actual=JSON.stringify(report,null,2)+'\n';
if(actual!==expected)throw Error('Entire original report differs');
const receipt={schema:'p196-exact-paired-thirteen-original-review-reproduction-v1',status:'PASS_WHOLE_REPORT_BYTE_IDENTICAL',runtime:process.version,checker:pin(code),input:pin(raw),report:pin(actual),checks:report.check_count,findings:report.finding_count,original_stages:3,review_native_processes:0,provider_original_acquisitions:0,ref_mutations:0};
fs.writeFileSync(path.join(root,'REPRODUCTION_RESULT.json'),JSON.stringify(receipt,null,2)+'\n');
console.log(JSON.stringify(receipt));
