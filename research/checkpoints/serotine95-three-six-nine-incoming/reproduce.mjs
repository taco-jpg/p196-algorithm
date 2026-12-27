import fs from 'node:fs';
const read=p=>fs.readFileSync(new URL(p,import.meta.url),'utf8');
const U=new Function(read('evidence_utilities.js')+'\nreturn makeEvidenceUtilities;')()();
const G=new Function(read('evidence_utilities.js')+'\nreturn defsGitBlob;')();
const P=new Function(read('LEAN_TEXT.js')+'\nreturn {declarations,explicitArguments,auditExamples};')();
const m=JSON.parse(read('AUTHOR_INPUTS_MANIFEST.json'));let full='';
for(const p of m.parts){const s=read(p.path),b=U.utf8encode(s);if(b.length!==p.bytes||U.sha256(b)!==p.sha256||G(b,U)!==p.git_blob_sha)throw Error('Part mismatch '+p.path);full+=s;}
const b=U.utf8encode(full);if(b.length!==m.assembled.bytes||U.sha256(b)!==m.assembled.sha256||G(b,U)!==m.assembled.git_blob_sha)throw Error('Complete input mismatch');
const input=JSON.parse(full),r=new Function(read('review_source.js')+'\nreturn reviewThreeSixNine;')()(input,U,G,P);
if(JSON.stringify(r)!==JSON.stringify(JSON.parse(read('AUTHOR_CHECKS.json'))))throw Error('Returned checker mismatch');
const a=JSON.parse(read('SOURCE_ASSEMBLY.json'));if(a.header+a.declarations.map(d=>d.whole).join('')+a.footer!==input.files.source.content)throw Error('Source assembly mismatch');
console.log(JSON.stringify({status:r.status,checks_passed:r.checks_passed,checks_failed:r.checks_failed,native_acceptance:false}));
if(r.checks_failed)process.exitCode=1;
