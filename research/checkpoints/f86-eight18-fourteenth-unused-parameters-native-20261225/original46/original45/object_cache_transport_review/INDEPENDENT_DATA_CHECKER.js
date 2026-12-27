
function utf8(s) {
 const out=[];
 for (const ch of s) {
  const c=ch.codePointAt(0);
  if(c<128)out.push(c);
  else if(c<2048)out.push(192|(c>>6),128|(c&63));
  else if(c<65536)out.push(224|(c>>12),128|((c>>6)&63),128|(c&63));
  else out.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));
 }
 return out;
}
function padded(bytes) {
 const a=bytes.slice(),bits=bytes.length*8;
 a.push(128);while(a.length%64!==56)a.push(0);
 const hi=Math.floor(bits/4294967296),lo=bits>>>0;
 for(const x of [hi,lo])for(let sh=24;sh>=0;sh-=8)a.push((x>>>sh)&255);
 return a;
}
function sha256bytes(bytes) {
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],a=padded(bytes),w=new Int32Array(64);
 const rr=(v,n)=>(v>>>n)|(v<<(32-n));
 for(let o=0;o<a.length;o+=64){
  for(let i=0;i<16;i++)w[i]=(a[o+i*4]<<24)|(a[o+i*4+1]<<16)|(a[o+i*4+2]<<8)|a[o+i*4+3];
  for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rr(x,7)^rr(x,18)^(x>>>3))+w[i-7]+(rr(y,17)^rr(y,19)^(y>>>10)))|0;}
  let [A,B,C,D,E,F,G,H]=h;
  for(let i=0;i<64;i++){const t1=(H+(rr(E,6)^rr(E,11)^rr(E,25))+((E&F)^(~E&G))+K[i]+w[i])|0,t2=((rr(A,2)^rr(A,13)^rr(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+t1)|0;D=C;C=B;B=A;A=(t1+t2)|0;}
  [A,B,C,D,E,F,G,H].forEach((v,i)=>h[i]=(h[i]+v)|0);
 }
 return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}
function sha1bytes(bytes){
 const a=padded(bytes),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],w=new Int32Array(80);
 const rl=(v,n)=>(v<<n)|(v>>>(32-n));
 for(let o=0;o<a.length;o+=64){
  for(let i=0;i<16;i++)w[i]=(a[o+i*4]<<24)|(a[o+i*4+1]<<16)|(a[o+i*4+2]<<8)|a[o+i*4+3];
  for(let i=16;i<80;i++)w[i]=rl(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);
  let[A,B,C,D,E]=h;
  for(let i=0;i<80;i++){let f,k;if(i<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(i<40){f=B^C^D;k=0x6ed9eba1;}else if(i<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}const t=(rl(A,5)+f+E+k+w[i])|0;E=D;D=C;C=rl(B,30);B=A;A=t;}
  [A,B,C,D,E].forEach((v,i)=>h[i]=(h[i]+v)|0);
 }
 return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}
function fingerprint(s){const b=utf8(s);return{bytes:b.length,sha256:sha256bytes(b),git_blob_sha1:sha1bytes(utf8("blob "+b.length+"\0").concat(b)),mode:"100644"};}

function verifyObjectUnit(b,tree,bindings,originalCanonical,originalDecoded,actualTenthManifest,actualHelper,rawCommit,normalCommit){
 const checks=[];function ck(label,x){checks.push({label,passed:!!x});if(!x)throw new Error(label);}
 const id=(p,s)=>{const f=fingerprint(b[p]);for(const k of ["bytes","sha256","git_blob_sha1"])ck(p+" "+k,f[k]===s[k]);return f;};
 const eq=(a,z)=>JSON.stringify(a)===JSON.stringify(z);
 const manifest=JSON.parse(b["SOURCE_MANIFEST.json"]), contract=JSON.parse(b["CACHE_OBJECT_TRANSPORT_CONTRACT.json"]);
 const rows=tree.tree.filter(r=>r.type==="blob");ck("exact nontruncated 44-body tree",tree.truncated===false&&rows.length===44&&Object.keys(b).length===44&&bindings.length===44);
 for(const row of rows){ck("available whole body "+row.path,typeof b[row.path]==="string");const f=fingerprint(b[row.path]);ck("current actual Git identity "+row.path,row.mode==="100644"&&row.sha===f.git_blob_sha1&&row.size===f.bytes);const x=bindings.find(x=>x.path===row.path);ck("previous whole acquisition binding "+row.path,!!x&&x.identity.sha256===f.sha256&&x.identity.git_blob_sha1===f.git_blob_sha1&&x.identity.bytes===f.bytes);}
 ck("exact excluded self-hash manifest",eq(manifest.exclusions,["SOURCE_MANIFEST.json"])&&manifest.rows.length===43&&new Set(manifest.rows.map(r=>r.path)).size===43);
 for(const r of manifest.rows)id(r.path,r);
 ck("manifest plus self exactly covers packet",eq([...manifest.rows.map(r=>r.path),"SOURCE_MANIFEST.json"].sort(),Object.keys(b).sort()));
 ck("disabled unit only contract",contract.enabled===false&&contract.approved_adaptation_pending.whole_package_approval===false&&contract.approved_adaptation_pending.workflow_activation===false&&contract.approved_adaptation_pending.ref_actions===0);
 const baseline=b["reference/PROPOSED_SOURCE_PRESEED.py.txt"],object=b["PROPOSED_OBJECT_PRESEED.py.txt"],combined=b["PROPOSED_SOURCE_THEN_OBJECT.py.txt"];
 id("reference/PROPOSED_SOURCE_PRESEED.py.txt",contract.baseline_source_preseed);id("PROPOSED_OBJECT_PRESEED.py.txt",contract.scripts.object);id("PROPOSED_SOURCE_THEN_OBJECT.py.txt",contract.scripts.composed);
 ck("exact old-source LF object-unit forward",combined===baseline+"\n"+object);ck("exact composition inverse",combined.slice(0,baseline.length)===baseline&&combined.slice(baseline.length)==="\n"+object);
 const ap=JSON.parse(b["SOURCE_APPEND_DELTA.json"]);ck("single exact append at old byte boundary",ap.groups.length===1&&ap.groups[0].byte_offset===fingerprint(baseline).bytes&&ap.groups[0].before===""&&ap.groups[0].after==="\n"+object);
 const wd=JSON.parse(b["WORKFLOW_DELTA.json"]);ck("one workflow exact block",wd.groups.length===1&&wd.groups[0].count===1);id(wd.baseline_file,wd.baseline);id(wd.proposed_file,wd.proposed);
 const g=wd.groups[0],before=b[wd.baseline_file],after=b[wd.proposed_file];ck("unique workflow baseline occurrence",before.split(g.before).length===2);ck("unique workflow proposed occurrence",after.split(g.after).length===2);ck("whole workflow forward",before.replace(g.before,g.after)===after);ck("whole workflow inverse",after.replace(g.after,g.before)===before);
 const indent=x=>x.split("\n").map(l=>"          "+l).join("\n").replace(/          $/,"");
 ck("workflow before exact source script indentation",g.before===indent(baseline));ck("workflow after exact composed script indentation",g.after===indent(combined));
 const accepted=JSON.parse(b["ACCEPTED_EIGHT49_RECORD.json"]),ref=JSON.parse(b["reference/ACCEPTED_INPUTS43.json"]),actual=JSON.parse(actualTenthManifest);
 ck("exact accepted record and reference row42",eq(accepted,ref.imports[42]));ck("exact actual Tenth44 row42",eq(accepted,actual.imports[42]));ck("exact source descriptor",eq(accepted.source,contract.unchanged_source_provider));ck("exact object descriptor",eq(accepted.object,contract.original_object_provider));
 const parseLiteral=name=>JSON.parse(object.match(new RegExp(name+" = json\\.loads\\(r'''([^']+)'''\\)"))[1]);
 ck("script exact object authority",eq(parseLiteral("OBJECT_EXPECTED"),accepted.object));ck("script exact source authority",eq(parseLiteral("SOURCE_EXPECTED"),accepted.source));
 const carrier=JSON.parse(b["object_cache_carrier/MANIFEST.json"]);id("object_cache_carrier/MANIFEST.json",contract.carrier.manifest);
 ck("carrier exact original provider and acceptance",eq(carrier.original_provider,accepted.object)&&eq(carrier.original_acceptance,accepted.original_acceptance));
 ck("carrier exact original raw identity",eq(carrier.decoded_object,originalDecoded)&&eq(carrier.decoded_object,contract.carrier.decoded_object));
 ck("22 exact chunks",carrier.chunks.length===22);
 let canonical="";
 for(let i=0;i<22;i++){const r=carrier.chunks[i],p="object_cache_carrier/"+r.path,expected="parts/object.part"+String(i).padStart(3,"0")+".base64";ck("ordered chunk "+i,r.index===i&&r.path===expected);id(p,r);const s=b[p];ck("strict chunk framing "+i,s.endsWith("\n")&&s.split("\n").length===2&&!s.includes("\r")&&s.length-1===r.base64_characters&&r.base64_characters<=262144);canonical+=s.slice(0,-1);}
 canonical+="\n";ck("exact previously decoded original carrier equality",canonical===originalCanonical);const cfp=fingerprint(canonical);for(const k of ["bytes","sha256","git_blob_sha1"])ck("canonical whole "+k,cfp[k]===contract.carrier.canonical_with_one_LF[k]);
 id("reference/RESTORE_IMPORTS.py.txt",contract.resolver);ck("unchanged full current Tenth helper",b["reference/RESTORE_IMPORTS.py.txt"]===actualHelper);
 for(const s of contract.resolver.sections){const lines=b["reference/RESTORE_IMPORTS.py.txt"].split("\n");ck("whole helper cited section "+s.first_line,lines.slice(s.first_line-1,s.last_line).join("\n")+"\n"===s.text);}
 id("reference/SOURCE_CACHE_UNIT_REVIEW.json",contract.genuine_source_preseed_review);ck("prior review only old source unit",contract.genuine_source_preseed_review.current_object_unit_approval===false);
 ck("raw Git commit actual one parent",rawCommit.sha==="926b29916957e503d5004b663af19d3e3b73d534"&&rawCommit.parents.length===1&&rawCommit.parents[0].sha==="1ae9e87507af9c2180e21e3d8c84ce2ede5d1077"&&rawCommit.tree.sha==="51a95a6e58da01972e6fcafcb72671bed42abc0a");
 ck("actual exactly44 additions",normalCommit.files.length===44&&normalCommit.files.every(f=>f.status==="added"&&f.filename.startsWith("research/checkpoints/f86-eight49-object-cache-transport-20261225/")));
 ck("current object mode separate original modes",contract.current_cache_mode===292&&contract.original_object_mode===420&&contract.original_source_mode===null);
 return {status:"PASS_INDEPENDENT_OBJECT_CACHE_UNIT_DATA_REVIEW",checks,hashes:Object.fromEntries(Object.keys(b).map(p=>[p,fingerprint(b[p])])),canonical:cfp,original_decoded_identity:originalDecoded};
}
