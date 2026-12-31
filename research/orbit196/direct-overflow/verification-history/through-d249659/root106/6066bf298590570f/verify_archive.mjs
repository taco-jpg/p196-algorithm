function utf8(s){const o=[];for(let i=0;i<s.length;i++){let c=s.charCodeAt(i);if(c>=0xd800&&c<=0xdbff){const d=s.charCodeAt(i+1);if(d>=0xdc00&&d<=0xdfff){c=0x10000+((c-0xd800)<<10)+(d-0xdc00);i++;}else c=0xfffd;}else if(c>=0xdc00&&c<=0xdfff)c=0xfffd;if(c<128)o.push(c);else if(c<2048)o.push(192|(c>>6),128|(c&63));else if(c<65536)o.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else o.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return o;}
function padded(a){const n=a.length,b=a.slice();b.push(128);while(b.length%64!==56)b.push(0);const hi=Math.floor(n/0x20000000),lo=(n*8)>>>0;for(let s=24;s>=0;s-=8)b.push((hi>>>s)&255);for(let s=24;s>=0;s-=8)b.push((lo>>>s)&255);return b;}
function hex(a){return a.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function rol(x,n){return (x<<n)|(x>>>(32-n));} function ror(x,n){return (x>>>n)|(x<<(32-n));}
function sha1(data){const b=padded(data);let h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];for(let p=0;p<b.length;p+=64){const w=[];for(let i=0;i<16;i++)w[i]=(b[p+4*i]<<24)|(b[p+4*i+1]<<16)|(b[p+4*i+2]<<8)|b[p+4*i+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,c,d,e,f]=h;for(let i=0;i<80;i++){let q,k;if(i<20){q=(c&d)|(~c&e);k=0x5a827999;}else if(i<40){q=c^d^e;k=0x6ed9eba1;}else if(i<60){q=(c&d)|(c&e)|(d&e);k=0x8f1bbcdc;}else{q=c^d^e;k=0xca62c1d6;}const t=(rol(a,5)+q+f+k+w[i])|0;f=e;e=d;d=rol(c,30);c=a;a=t;}h=h.map((v,i)=>(v+[a,c,d,e,f][i])|0);}return hex(h);}
function sha256(data){const k=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];const b=padded(data);let h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];for(let p=0;p<b.length;p+=64){const w=[];for(let i=0;i<16;i++)w[i]=(b[p+4*i]<<24)|(b[p+4*i+1]<<16)|(b[p+4*i+2]<<8)|b[p+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(ror(x,7)^ror(x,18)^(x>>>3))+w[i-7]+(ror(y,17)^ror(y,19)^(y>>>10)))|0;}let[a,c,d,e,f,g,j,l]=h;for(let i=0;i<64;i++){const t1=(l+(ror(f,6)^ror(f,11)^ror(f,25))+((f&g)^(~f&j))+k[i]+w[i])|0;const t2=((ror(a,2)^ror(a,13)^ror(a,22))+((a&c)^(a&d)^(c&d)))|0;l=j;j=g;g=f;f=(e+t1)|0;e=d;d=c;c=a;a=(t1+t2)|0;}h=h.map((v,i)=>(v+[a,c,d,e,f,g,j,l][i])|0);}return hex(h);}
function pin(s){const b=typeof s==="string"?utf8(s):s;return {bytes:b.length,sha256:sha256(b),blob:sha1(utf8("blob "+b.length+"\0").concat(b))};}





export function verifyBoundaryThinControlArchive(D,I,S,R,parts,P,manifestText) {
 const checks=[];const need=(v,m)=>{checks.push({check:m,passed:!!v});if(!v)throw Error(m);};
 const normal=p=>({bytes:p.bytes,sha256:p.sha256,blob:p.git_blob??p.blob});
 const exact=(b,p,m)=>need(JSON.stringify(pin(b))===JSON.stringify(normal(p)),m);
 need(D.codec==='CONCATENATE_PARTS_REMOVING_ONE_FINAL_LF_PER_PART_THEN_BASE64_DECODE_TO_ZIP','physical codec');
 need(D.part_count===D.parts.length&&D.parts.length===parts.length,'complete part count');
 let encoded='';
 for(let i=0;i<parts.length;i++){
  const p=D.parts[i],s=parts[i];
  need(p.relative_path==='parts/'+String(i).padStart(4,'0')+'.b64','ordered part name '+i);
  exact(s,p,'whole physical part '+i);
  need(s.endsWith('\n')&&s.indexOf('\n')===s.length-1,'one final LF '+i);
  const t=s.slice(0,-1);need(i===parts.length-1||t.length===240000,'fixed chunk '+i);
  encoded+=t;
 }
 need(encoded.length%4===0&&/^[A-Za-z0-9+/]*={0,2}$/.test(encoded),'canonical base64 alphabet');
 const table='ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/',bytes=[];
 for(let i=0;i<encoded.length;i+=4){
  const a=table.indexOf(encoded[i]),b=table.indexOf(encoded[i+1]),c=encoded[i+2]==='='?0:table.indexOf(encoded[i+2]),d=encoded[i+3]==='='?0:table.indexOf(encoded[i+3]);
  if(a<0||b<0||c<0||d<0)throw Error('invalid base64 quartet');
  bytes.push((a<<2)|(b>>4));
  if(encoded[i+2]!=='=')bytes.push(((b&15)<<4)|(c>>2));
  if(encoded[i+3]!=='=')bytes.push(((c&3)<<6)|d);
 }
 exact(bytes,D.archive,'complete reconstructed ZIP byte identity');
 const u16=o=>bytes[o]|bytes[o+1]<<8;
 const u32=o=>(bytes[o]|bytes[o+1]<<8|bytes[o+2]<<16|bytes[o+3]<<24)>>>0;
 let e=bytes.length-22;while(e>=Math.max(0,bytes.length-65557)&&u32(e)!==0x06054b50)e--;
 need(e>=0&&e+22+u16(e+20)===bytes.length,'complete ZIP end record');
 need(u16(e+4)===0&&u16(e+6)===0&&u16(e+8)===u16(e+10),'single-disk ZIP');
 need(u16(e+10)===I.member_count&&I.member_count===I.members.length,'complete central member count');
 let o=u32(e+16);need(o+u32(e+12)===e,'central-directory bounds');
 const inventory=new Map(I.members.map(x=>[x.path,x]));need(inventory.size===I.member_count,'distinct inventory members');
 const names=[];
 for(let i=0;i<I.member_count;i++){
  need(u32(o)===0x02014b50,'central signature '+i);
  const flags=u16(o+8),method=u16(o+10),crc=u32(o+16),compressed=u32(o+20),size=u32(o+24),nl=u16(o+28),xl=u16(o+30),cl=u16(o+32),offset=u32(o+42);
  const chars=bytes.slice(o+46,o+46+nl);need(chars.every(x=>x<128),'controlled ASCII path '+i);
  const name=String.fromCharCode(...chars);names.push(name);
  need(inventory.has(name)&&inventory.get(name).bytes===size,'member size '+name);
  need((flags&1)===0&&(flags&8)===0&&method===8,'ordinary unencrypted DEFLATE '+name);
  need(u32(offset)===0x04034b50&&u16(offset+6)===flags&&u16(offset+8)===method&&u32(offset+14)===crc&&u32(offset+18)===compressed&&u32(offset+22)===size,'local/central headers '+name);
  const ln=u16(offset+26),le=u16(offset+28),start=offset+30+ln+le;
  need(String.fromCharCode(...bytes.slice(offset+30,offset+30+ln))===name&&start+compressed<=u32(e+16),'local name/data bounds '+name);
  o+=46+nl+xl+cl;
 }
 need(o===e&&new Set(names).size===names.length&&JSON.stringify(names)===JSON.stringify([...inventory.keys()].sort()),'complete ordered ZIP inventory');
 need(D.status===I.status&&D.status===R.status,'export status joins');
 need(D.status==='EXACT_FROZEN_CONTROL_SNAPSHOT'&&R.target_native_evidence_exported===false&&R.target_native_acceptance_imputed===false&&R.new_native_actions===0&&R.source_context_modified===false&&R.original_partial_context_completion_imputed===false,'control-only export scope');
 need(R.provider_count===128&&R.graph_count===129&&R.target_count===1&&R.full_theorem_assertions===2&&R.definition_signatures===1&&R.axiom_endpoint_count===3,'thin128/129 control scope');
 need(JSON.stringify(normal(R.frozen_manifest))===JSON.stringify({bytes:242168,sha256:'647ea57fb36148b5d6f8d3e7a42d025ebd03c844f13632b9f8b7de8fd1ead02c',blob:'d678013910d8bd8a7cc916d7f324a95a45585179'}),'actual frozen thin manifest');
 need(R.provider_references.length===128&&Object.keys(P.providers).length===128&&new Set(R.provider_references.map(x=>x.module)).size===128,'complete128 provider references');
 for(const row of R.provider_references){
  need(P.providers[row.module]&&JSON.stringify(normal(row))===JSON.stringify(normal(P.providers[row.module].object)),'literal provider reference '+row.module);
 }
 exact(manifestText,R.frozen_manifest,'complete frozen manifest body');
 const M=JSON.parse(manifestText);
 need(M.provider_count===128&&M.target_count===1&&M.graph_count===129&&M.full_theorem_assertions===2&&M.definition_signatures===1&&M.axiom_endpoint_count===3,'literal prepared manifest scope');
 need(M.files.length===R.frozen_members&&new Set(M.files.map(x=>x.relative_path)).size===M.files.length,'complete frozen member list');
 for(const row of M.files){
  const member=inventory.get('context/'+row.relative_path);
  need(member&&JSON.stringify(normal(member))===JSON.stringify(normal(row)),'manifest-to-archive identity '+row.relative_path);
 }
 need(JSON.stringify(normal(inventory.get('context/controls/manifest.json')))===JSON.stringify(normal(R.frozen_manifest)),'archived original manifest identity');
 need(JSON.stringify(normal(inventory.get('context/path_map.json')))===JSON.stringify(normal(R.control_map)),'archived original control map identity');
 const contextNames=names.filter(x=>x.startsWith('context/'));
 need(contextNames.length===M.files.length+2&&I.member_count===contextNames.length+3,'only frozen files, manifest/map and three export metadata members');
 need(contextNames.length===Object.keys(S).length&&contextNames.length===R.exported_context_members,'complete path-to-subject mapping');
 for(const [rel,row] of Object.entries(S)){
  need(row.archive_member==='context/'+rel&&inventory.has(row.archive_member),'subject member '+rel);
  need(JSON.stringify(normal(row))===JSON.stringify(normal(inventory.get(row.archive_member))),'subject identity '+rel);
 }
 return {schema:'p196.boundary.thin-clock.remote-control-archive-readback.v1',status:'PASS_EXACT_PHYSICAL_ARCHIVE_TRANSPORT',
  passed:checks.length,failed:0,checks,parts:parts.length,archive:pin(bytes),members:I.member_count,
  independent_base64_decode:true,independent_zip_directory_checks:true,independent_inflate:false,
  qualification:'All physical parts and reconstructed ZIP bytes are independently hashed. Directory size/path and inventory/subject mappings are checked. Member decompression was performed by the exact local export controller and is not claimed repeated here.',
  native_actions:0,provider_rebuilds:0,provider_replays:0};
}
