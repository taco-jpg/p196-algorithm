
function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a;}
function b64decode(s){const tab="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];let n=0,b=0;for(const c of s){const v=tab.indexOf(c);if(v<0)continue;n=(n<<6)|v;b+=6;if(b>=8){b-=8;a.push((n>>b)&255);}}return a;}
function padded(a){const n=a.length,z=new Uint8Array(Math.ceil((n+9)/64)*64);z.set(a);z[n]=128;const h=Math.floor(n/536870912),l=(n*8)>>>0;for(let i=0;i<4;i++){z[z.length-8+i]=(h>>>((3-i)*8))&255;z[z.length-4+i]=(l>>>((3-i)*8))&255;}return z;}
const hex32=n=>(n>>>0).toString(16).padStart(8,"0"),rotr=(n,k)=>(n>>>k)|(n<<(32-k));
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const z=padded(a);for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+4*i]<<24)|(z[o+4*i+1]<<16)|(z[o+4*i+2]<<8)|z[o+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))|0;}let [a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}H=H.map((v,i)=>(v+[a,b,c,d,e,f,g,h][i])|0);}return H.map(hex32).join("");}
function sha1(a){let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const z=padded(a),rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+i*4]<<24)|(z[o+i*4+1]<<16)|(z[o+i*4+2]<<8)|z[o+i*4+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=H;for(let i=0;i<80;i++){const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,t=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}H=H.map((x,i)=>(x+[a,b,c,d,e][i])|0);}return H.map(hex32).join("");}
function gitBlob(a){const h=utf8("blob "+a.length+"\0"),b=new Uint8Array(h.length+a.length);b.set(h);b.set(a,h.length);return sha1(b);}
function raw(result){const r=result.structuredContent||result;return r.encoding==="base64"?b64decode(r.content):utf8(r.content);}
function pin(result){const a=raw(result);return{bytes:a.length,sha256:sha256(a)};}
function canon(x){if(Array.isArray(x))return"["+x.map(canon).join(",")+"]";if(x&&typeof x==="object")return"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";return JSON.stringify(x);}
function eq(a,b,l){if(canon(a)!==canon(b))throw Error("Mismatch: "+l);}
function check(v,l){if(!v)throw Error("Check failed: "+l);}

function pinText(s){const b=utf8(s);return {bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};}
function physicalFourPreparationModel(payload) {
  const P = pinText;
  const J = value => JSON.stringify(value, null, 2) + "\n";
  const spec = JSON.parse(payload["input.json"]);
  const authority = JSON.parse(payload["SOURCE_AUTHORITIES.json"]);
  const old = JSON.parse(payload["ACCEPTED_CONTEXTS.json"]);
  const projection = JSON.parse(payload["PREPARATION_PROJECTION.json"]);
  const staged = {};
  const add = (path, raw) => {
    if (path in staged) throw Error("Duplicate prepared member " + path);
    const pin = P(raw);
    staged[path] = { bytes: pin.bytes, sha256: pin.sha256 };
  };
  for (const name of ["physical_four_gate.py", "successor_gate.py",
    "consumer_runtime_hydrate.py", "lean_source.py",
    "accepted_context_binding.py", "source_authority_binding.py"]) add(name, payload[name]);
  for (const name of old.semantic_order) {
    for (const suffix of [".lean", ".olean", ".trace"]) {
      const descriptor = old.materials[name].material[suffix];
      if (!descriptor) continue;
      staged["work/" + name.replaceAll(".", "/") + suffix] =
        { bytes: descriptor.bytes, sha256: descriptor.sha256 };
    }
  }
  for (const row of spec.modules) {
    const short = row.module.split(".").at(-1);
    add("work/" + row.module.replaceAll(".", "/") + ".lean", payload["sources/" + short + ".lean.txt"]);
    add(row.audit_path, payload[row.audit_path]);
  }
  const required = new Set(["SOURCE_AUTHORITIES.json"]);
  for (const item of authority.modules) {
    for (const name of [item.packet_file, item.source_file, item.audit_file, item.metadata_file]) required.add(name);
    for (const review of item.reviews) required.add(review.file);
  }
  for (const name of [...required].sort()) {
    if (!name.startsWith("sources/") && !name.startsWith("audits/")) add("provenance/" + name, payload[name]);
  }
  for (const name of Object.keys(old.evidence).sort()) add("provenance/" + name, payload[name]);
  for (const name of ["input.json", "ACCEPTED_CONTEXTS.json"]) add("provenance/" + name, payload[name]);
  const sourceReceipt = {
    schema: "p196-r91-four-current-source-review-bindings-v1",
    status: "ALL_4_CURRENT_SOURCES_8_FULL_AUDITS_AND_4_REVIEW_RECORDS_VALIDATED_NO_NATIVE",
    module_count: 4,
    full_endpoint_count: 8,
    independent_review_record_count: 4,
    modules: authority.modules.map((item, index) => ({
      module: item.module, source: item.source, audit: item.audit,
      packet: item.packet, review_blobs: item.reviews.map(review => review.pin.git_blob),
      full_endpoint_count: authority.endpoint_counts[index]
    })),
    native_processes: 0, dependency_compilations: 0, dependency_replays: 0,
    provider_proof_archives_downloaded: 0
  };
  add("provenance/ACCEPTED_CONTEXT_VALIDATION.json", J(projection.accepted_context_receipt));
  add("provenance/ACCEPTED_IMPORT_COPY_RECEIPT.json", J(projection.copy_receipt_projection));
  add("provenance/SOURCE_VALIDATION.json", J(sourceReceipt));
  function componentCompare(left, right) {
    const a = left.split("/"), b = right.split("/");
    for (let i = 0; i < Math.min(a.length, b.length); i++) {
      if (a[i] !== b[i]) return a[i] < b[i] ? -1 : 1;
    }
    return a.length - b.length;
  }
  const orderedFiles = Object.fromEntries(Object.keys(staged).sort(componentCompare).map(path => [path, staged[path]]));
  const control = {
    schema: "p196-r91-physical-four-control-v1", status: spec.status,
    modules: spec.modules, dependencies: spec.dependencies,
    accepted_imports: spec.accepted_imports, source_authorities: spec.source_authorities,
    toolchain: spec.toolchain, checker_commit: spec.checker_commit,
    runtime: spec.runtime, source_origins: spec.source_origins,
    dependency_compilations: 0, dependency_replays: 0, files: orderedFiles
  };
  return { control, raw: J(control), source_receipt: sourceReceipt, staged: orderedFiles,
    accepted_context_receipt: projection.accepted_context_receipt,
    copy_receipt_projection: projection.copy_receipt_projection };
}
