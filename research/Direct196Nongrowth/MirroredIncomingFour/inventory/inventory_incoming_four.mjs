
const INCOMING4_HARNESS_HISTORY={
  "failed_program": {
    "bytes": 38684,
    "sha256": "2c0c0647aaeb32e82cce7af99107206561984f3f148f087d7d763570568bc6b8",
    "git_blob": "33ade475b021bde1d34d1516899902b27a130ac3"
  },
  "error": "Error: Inventory check failed: base3:review_public_type",
  "cause": "The Base3 existing review stores its public type with the exact seven-byte ` := by\\n` delimiter; the initial inventory assertion expected the delimiter-free representation used by Base2/Base0.",
  "correction": "Compare the Base3 review to the exact source declaration prefix including that delimiter; retain delimiter-free equality for Base2/Base0.",
  "source_or_audit_changed": false,
  "controller_changed": false,
  "native_executions": 0
};
// Inventory only; no host, provider, native, workflow, or ref actions.
function utf8(s){
 const out=[];
 for(let i=0;i<s.length;i++){
  let c=s.charCodeAt(i);
  if(c>=0xd800&&c<=0xdbff){const d=s.charCodeAt(i+1);if(d>=0xdc00&&d<=0xdfff){c=0x10000+((c-0xd800)<<10)+d-0xdc00;i++;}else c=0xfffd;}
  else if(c>=0xdc00&&c<=0xdfff)c=0xfffd;
  if(c<0x80)out.push(c);else if(c<0x800)out.push(0xc0|(c>>6),0x80|(c&63));
  else if(c<0x10000)out.push(0xe0|(c>>12),0x80|((c>>6)&63),0x80|(c&63));
  else out.push(0xf0|(c>>18),0x80|((c>>12)&63),0x80|((c>>6)&63),0x80|(c&63));
 }
 return new Uint8Array(out);
}
function padded(bytes){
 const n=bytes.length,size=Math.ceil((n+9)/64)*64,out=new Uint8Array(size);
 out.set(bytes);out[n]=128;
 const hi=Math.floor(n/536870912),lo=(n*8)>>>0;
 for(let j=0;j<4;j++){out[size-8+j]=(hi>>>(24-8*j))&255;out[size-4+j]=(lo>>>(24-8*j))&255;}
 return out;
}
function hexWords(a){return a.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha256(bytes){
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],b=padded(bytes),w=new Uint32Array(64);
 const ro=(x,n)=>(x>>>n)|(x<<(32-n));
 for(let off=0;off<b.length;off+=64){
  for(let i=0;i<16;i++)w[i]=(b[off+4*i]<<24)|(b[off+4*i+1]<<16)|(b[off+4*i+2]<<8)|b[off+4*i+3];
  for(let i=16;i<64;i++){const a=w[i-15],c=w[i-2];w[i]=(w[i-16]+(ro(a,7)^ro(a,18)^(a>>>3))+w[i-7]+(ro(c,17)^ro(c,19)^(c>>>10)))>>>0;}
  let[a,c,d,e,f,g,h,j]=H;
  for(let i=0;i<64;i++){
   const t1=(j+(ro(f,6)^ro(f,11)^ro(f,25))+((f&g)^(~f&h))+K[i]+w[i])>>>0;
   const t2=((ro(a,2)^ro(a,13)^ro(a,22))+((a&c)^(a&d)^(c&d)))>>>0;
   j=h;h=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=a;a=(t1+t2)>>>0;
  }
  const v=[a,c,d,e,f,g,h,j];for(let i=0;i<8;i++)H[i]=(H[i]+v[i])>>>0;
 }
 return hexWords(H);
}
function sha1(bytes){
 const H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],b=padded(bytes),w=new Uint32Array(80);
 const rot=(x,n)=>(x<<n)|(x>>>(32-n));
 for(let off=0;off<b.length;off+=64){
  for(let i=0;i<16;i++)w[i]=(b[off+4*i]<<24)|(b[off+4*i+1]<<16)|(b[off+4*i+2]<<8)|b[off+4*i+3];
  for(let i=16;i<80;i++)w[i]=rot(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);
  let[a,c,d,e,f]=H;
  for(let i=0;i<80;i++){let x,k;if(i<20){x=(c&d)|(~c&e);k=0x5a827999;}else if(i<40){x=c^d^e;k=0x6ed9eba1;}else if(i<60){x=(c&d)|(c&e)|(d&e);k=0x8f1bbcdc;}else{x=c^d^e;k=0xca62c1d6;}
   const t=(rot(a,5)+x+f+k+w[i])>>>0;f=e;e=d;d=rot(c,30);c=a;a=t;}
  const v=[a,c,d,e,f];for(let i=0;i<5;i++)H[i]=(H[i]+v[i])>>>0;
 }return hexWords(H);
}
function gitBlob(b){const h=utf8("blob "+b.length+"\0"),all=new Uint8Array(h.length+b.length);all.set(h);all.set(b,h.length);return sha1(all);}
function pinText(s){const b=utf8(s);return{bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};}

function computeGitTrees(filePins){
 const root={files:new Map(),dirs:new Map()};
 for(const [path,pin] of Object.entries(filePins)){
   const parts=path.split("/");
   if(!path||parts.some(p=>!p||p==="."||p===".."||p.includes("\0"))||!/^[a-f0-9]{40}$/.test(pin.git_blob))throw Error("Invalid payload leaf "+path);
   let node=root;
   for(const part of parts.slice(0,-1)){if(node.files.has(part))throw Error("File/directory conflict");if(!node.dirs.has(part))node.dirs.set(part,{files:new Map(),dirs:new Map()});node=node.dirs.get(part);}
   const last=parts.at(-1);if(node.files.has(last)||node.dirs.has(last))throw Error("Duplicate or conflicting payload path");node.files.set(last,pin);
 }
 const trees={};
 function visit(node,path){
   const entries=[];
   for(const [name,pin] of node.files)entries.push({name,mode:"100644",type:"blob",sha:pin.git_blob,size:pin.bytes});
   for(const [name,child] of node.dirs)entries.push({name,mode:"40000",type:"tree",sha:visit(child,path?path+"/"+name:name).sha});
   entries.sort((a,b)=>{const aa=utf8(a.name+(a.type==="tree"?"/":"")),bb=utf8(b.name+(b.type==="tree"?"/":""));for(let i=0;i<Math.min(aa.length,bb.length);i++)if(aa[i]!==bb[i])return aa[i]-bb[i];return aa.length-bb.length;});
   const chunks=entries.map(e=>{const head=utf8(e.mode+" "+e.name+"\0"),out=new Uint8Array(head.length+20);out.set(head);for(let i=0;i<20;i++)out[head.length+i]=parseInt(e.sha.slice(2*i,2*i+2),16);return out;});
   const size=chunks.reduce((s,b)=>s+b.length,0),body=new Uint8Array(size);let off=0;for(const b of chunks){body.set(b,off);off+=b.length;}
   const header=utf8("tree "+body.length+"\0"),all=new Uint8Array(header.length+body.length);all.set(header);all.set(body,header.length);
   const record={sha:sha1(all),bytes:body.length,entries};trees[path]=record;return record;
 }
 return{root:visit(root,"").sha,trees};
}

function baseZeroBody(packet,path){
  if(!packet.files || !Object.prototype.hasOwnProperty.call(packet.files,path)) throw Error("Missing file: "+path);
  const x=packet.files[path];return typeof x==="string"?x:x.content;
}
function baseZeroDeclarations(source){
  const re=/^(?:(private) )?(theorem|def|abbrev) ([A-Za-z0-9_]+)\b/gm;
  const starts=[...source.matchAll(re)],out={};
  for(let i=0;i<starts.length;i++){
    const m=starts[i];let end=i+1<starts.length?starts[i+1].index:source.length;
    const stop=source.slice(m.index,end).search(/^(?:end |#print )/m);
    if(stop>=0)end=m.index+stop;
    if(out[m[3]])throw Error("Duplicate declaration "+m[3]);
    out[m[3]]={private:!!m[1],kind:m[2],name:m[3],text:source.slice(m.index,end).trimEnd()+"\n"};
  }
  return out;
}
function baseZeroSignature(declaration){
  const s=declaration.text||declaration;
  const match=/^(?:private )?(theorem|def|abbrev) ([A-Za-z0-9_]+)/.exec(s);
  if(!match)throw Error("No declaration head");
  let pos=match[0].length,first=-1,last=-1;const groups=[],names=[];
  while(pos<s.length){
    while(/\s/.test(s[pos]||""))pos++;
    if(s[pos]!== "("&&s[pos]!=="{"&&s[pos]!=="[")break;
    const open=s[pos],close={"(":")","{":"}","[":"]"}[open],start=pos;let depth=0,colon=-1;
    for(;pos<s.length;pos++){
      if(s[pos]===open)depth++;
      if(s[pos]===close){depth--;if(depth===0){pos++;break;}}
      if(depth===1&&s[pos]===":"&&colon<0)colon=pos;
    }
    if(depth!==0||colon<0)throw Error("Unclosed or untyped binder");
    if(first<0)first=start;last=pos;
    const raw=s.slice(start,pos),argNames=s.slice(start+1,colon).trim().split(/\s+/);
    groups.push({raw,names:argNames,type:s.slice(colon+1,pos-1).trim()});names.push(...argNames);
  }
  if(s[pos]!==":")throw Error("Result separator missing in "+match[2]);
  const colon=pos;
  const proofMarker=s.indexOf(" := by\n",colon),defMarker=s.indexOf(" :=\n",colon);
  if(proofMarker>=0)return {name:match[2],groups,names,arguments:s.slice(first,last),head:s.slice(0,colon+1),goal:s.slice(colon+2,proofMarker),declaration:s.slice(0,proofMarker+7),proof:s.slice(proofMarker+7).trimEnd()+"\n",fullType:s.slice(0,proofMarker)};
  if(defMarker>=0)return {name:match[2],groups,names,arguments:s.slice(first,last),head:s.slice(0,colon+1),result:s.slice(colon+1,defMarker).trim(),definition:s.slice(defMarker+4).trim(),fullType:s.slice(0,defMarker)};
  throw Error("Definition/proof delimiter missing "+match[2]);
}
function baseZeroCompact(s){return s.replace(/\s+/g," ").trim();}
function baseZeroUncomment(s){
  let out="",i=0,depth=0;
  while(i<s.length){
    if(depth){if(s.slice(i,i+2)==="/-"){depth++;i+=2;}else if(s.slice(i,i+2)==="-/"){depth--;i+=2;}else {if(s[i]==="\n")out+="\n";i++;}}
    else if(s.slice(i,i+2)==="/-"){depth=1;i+=2;}
    else if(s.slice(i,i+2)==="--"){while(i<s.length&&s[i]!=="\n")i++;}
    else out+=s[i++];
  }
  if(depth)throw Error("Unclosed Lean comment");return out;
}
function baseZeroBalanced(s){
  s=baseZeroUncomment(s);const stack=[],pairs={")":"(","}":"{","]":"[","⟩":"⟨"};
  for(const c of s){if("({[⟨".includes(c))stack.push(c);else if(Object.hasOwn(pairs,c)){if(stack.pop()!==pairs[c])return false;}}
  return stack.length===0;
}
function baseZeroTopSplit(s,op){
  const out=[];let depth=0,start=0;
  for(let i=0;i<s.length;i++){
    if("({[⟨".includes(s[i]))depth++;
    else if(")}]⟩".includes(s[i]))depth--;
    else if(depth===0&&s.slice(i,i+op.length)===op){out.push(s.slice(start,i).trim());start=i+op.length;i+=op.length-1;}
  }
  out.push(s.slice(start).trim());return out;
}
function baseZeroStripOuter(s){
  s=s.trim();
  while(s[0]==="("&&s[s.length-1]===")"){
    let d=0,whole=true;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(!d&&i<s.length-1){whole=false;break;}}
    if(!whole)break;s=s.slice(1,-1).trim();
  }return s;
}
function baseZeroAfterLets(s){
  s=baseZeroStripOuter(s);while(s.startsWith("let ")){const i=s.indexOf("\n");if(i<0)throw Error("Missing let body");s=s.slice(i+1).trim();}return s;
}
function baseZeroProjection(s,path){
  s=baseZeroAfterLets(s);
  for(const which of path){const chunks=baseZeroTopSplit(baseZeroAfterLets(s),"∧");if(chunks.length<2)throw Error("Invalid conjunction projection");
    s=which===1?chunks[0]:chunks.slice(1).join(" ∧ ");
  }return baseZeroAfterLets(s);
}
function baseZeroExpectedPin(raw,expected){
  const p=pinText(raw);return ["bytes","sha256","git_blob"].every(k=>expected[k]===undefined||expected[k]===p[k]);
}

const INCOMING4_EXPECTED_PINS={
  "bounded_packet_raw": {
    "bytes": 101139,
    "sha256": "16210b47ebf9e454d72f05f764e776af4934d7276219c5d42165c2c18f632ae0",
    "git_blob": "78f25c8b8df22a416ab3708c694ecccfc87df805"
  },
  "base2_packet_raw": {
    "bytes": 101517,
    "sha256": "70a0150b7b5ea95cd6cc4e9d42c4093d98005a04da136afc429b07f56672a069",
    "git_blob": "88db57160b4392e86b747bcf7e9e34f83eb41a39"
  },
  "base3_packet_raw": {
    "bytes": 92461,
    "sha256": "8cced05f20a241c8487f9bd9e8a7a58aea543b3edd06fbd75b29b612fc5ef893",
    "git_blob": "df0b7b81ac7f2a3c1a6b5ef28941ad7c9450529a"
  },
  "base0_packet_raw": {
    "bytes": 354993,
    "sha256": "a765f61e00d5fca74f5833cdd871a126781354936beeab329aad8f3ea0acf5a1",
    "git_blob": "066d4ac8a60c30be66369779353043adc1ea812c"
  },
  "bounded_review_raw": {
    "bytes": 16281,
    "sha256": "ec54a5c7858956d812299c0cf9b3099a327390b100362b3a6c2b0f9ba6aa3f1f",
    "git_blob": "cba52411c569cc48b33215e465921e21d552dbdb"
  },
  "base2_review_raw": {
    "bytes": 39572,
    "sha256": "61a17abeaffc92bb23a1c3bcfc12671f5df5fd59b8004b0fd7fb3026ce06f972",
    "git_blob": "8be4e5d371bb65ea42f7c8bc6c2d946a5c4613f4"
  },
  "base3_review_raw": {
    "bytes": 50933,
    "sha256": "bfd6fdb8676f45e08c1fd7478c7a351971d76a5d4af26b1df41d5d78fcc3a070",
    "git_blob": "77cb1fccf7a1e9e8d4b9ebe408f36f2690d6a187"
  },
  "base0_review_raw": {
    "bytes": 86812,
    "sha256": "b2e1297da3a9b548f53d6755f5d93b47555d39e77b6a3b0e110e1a56ed8be79c",
    "git_blob": "20b3c0ad12dcb4ad3b5146b4cbda1ba83cef39c8"
  },
  "p_column_packet_raw": {
    "bytes": 160744,
    "sha256": "cf2467630b3ece6c4aa7abad72fe9baa4725872ff1c5844932559beeb76f78cc",
    "git_blob": "5ab057f8410b9c4df9de863b02e02f2b57dff9f2"
  },
  "p_column_review_raw": {
    "bytes": 52581,
    "sha256": "d294e92359ec4180e8c36ff900418de6572e7ccaa78fbed01657e0c251b2a913",
    "git_blob": "69a5d6a0b2071c67df070479c8c7472ba8396126"
  },
  "eight_one_packet_raw": {
    "bytes": 209569,
    "sha256": "5aabd23dfd4e84d4a1c432ea2e05ac73e305c109cc0fd15161eab151f2585c41",
    "git_blob": "87482f3f01bcc9e56ad23920962212cdd3a3ac9b"
  },
  "eight_one_review_raw": {
    "bytes": 47252,
    "sha256": "01c9a922e7eba91902be8be11a152dcd5f4f76fb558a041f08d292ef9a7b38ef",
    "git_blob": "42d2dab1ef2fe2aee806be277840cd3c8e25c431"
  },
  "foundation_origin_raw": {
    "bytes": 2312,
    "sha256": "28eba607251532518ab704841021ea6f1e4db75a96568bf96432983c67d90f16",
    "git_blob": "1c5b8538edbd22b40841a0295cdc436d3060b53d"
  },
  "qnine_approval_raw": {
    "bytes": 9245,
    "sha256": "efb84c989be04292f44e53bbf6acfb7f395d6fc4e61c4ba4756d34850f5b6fd8",
    "git_blob": "8c23ba025a71a150db60178ee9c16236233c277f"
  },
  "qnine_ledger_raw": {
    "bytes": 43199,
    "sha256": "d13c6d1ee8430232a7c37564a428491ec100973a9d1bd8fb6afdc8546d823a74",
    "git_blob": "180c4234cccd62be491b10ea39694cf3053bb024"
  },
  "foundation_source_raw": {
    "bytes": 218799,
    "sha256": "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",
    "git_blob": "8a865176625283648a8a20dd2411ed77670eb0a2"
  },
  "qnine_source_raw": {
    "bytes": 8088,
    "sha256": "027a02f6dde9deb8270696803a6c9a804bbf04ed8f0619ea976d5df2351facc3",
    "git_blob": "9d126be665f37931b9463328eb24956c09ce4a87"
  },
  "physical4_control_raw": {
    "bytes": 46988,
    "sha256": "1be8fe18d419865614311ef09d1f200e3862634e5a655d2053e0abc3c72c6e7c",
    "git_blob": "92485eb44ecb9b8628c2837d63eefb8719100348"
  },
  "physical4_review_raw": {
    "bytes": 179011,
    "sha256": "72e18b08d14ec86c47bd66b8a51f1a405927610abbde9eba8bc74472c49b97e5",
    "git_blob": "0b7f21bb0b7cb10d3680c8cd30d60523723a97a2"
  },
  "physical4_transfer_manifest_raw": {
    "bytes": 7517,
    "sha256": "8f7c6f495706ce9147a7f2d464bcb71fe5a1f432b4f510ab54439e915041c5bd",
    "git_blob": "9740453b37afd03b75bc18c1d9b68cab551ca87e"
  },
  "physical4_accepted_contexts_raw": {
    "bytes": 28875,
    "sha256": "b65b3902e9b5ee9ddd28b92b3f85f736a3a14c9c74d365eea2bd945df90d1a56",
    "git_blob": "324b3a9a44c03bcc365059f62968da7895bf4289"
  },
  "inlet_approval_raw": {
    "bytes": 20799,
    "sha256": "9b11ca61e0fbaad8a19be541f264e2b3661f2fdc65a2bb6f65bb63d29885c0a2",
    "git_blob": "5230be7fda3e87218237f5711491f4c67a92f1da"
  }
};
const INCOMING4_SPECS=[
  {
    "key": "bounded",
    "short": "ElevenFiveFourMirroredBoundedBaseIncoming",
    "endpoint": "physical_bounded_base_incoming_rows",
    "arguments": 33,
    "files": 13,
    "review_checks": 140,
    "review_findings": 20
  },
  {
    "key": "base2",
    "short": "ElevenFiveFourMirroredBaseTwoIncoming",
    "endpoint": "physical_base_two_incoming_rows",
    "arguments": 31,
    "files": 13,
    "review_checks": 73,
    "review_findings": 18
  },
  {
    "key": "base3",
    "short": "ElevenFiveFourMirroredBaseThreeIncoming",
    "endpoint": "physical_base_three_incoming_rows",
    "arguments": 31,
    "files": 14,
    "review_checks": 201,
    "review_findings": 22
  },
  {
    "key": "base0",
    "short": "ElevenFiveFourMirroredBaseZeroIncoming",
    "endpoint": "physical_base_zero_incoming_rows",
    "arguments": 31,
    "files": 32,
    "review_checks": 239,
    "review_findings": 23
  }
];

function inventoryIncomingFamilies(inputsRaw,currentProgramRaw){
  const z=JSON.parse(inputsRaw),checks=[];
  const check=(id,pass,evidence)=>{if(!pass)throw Error("Inventory check failed: "+id);checks.push({id,pass:true,...(evidence===undefined?{}:{evidence})});};
  const samePin=(a,b)=>["bytes","sha256","git_blob"].every(k=>b[k]===undefined||a[k]===b[k]);
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const imports=source=>[...baseZeroUncomment(source).matchAll(/^import\s+([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
  const F="P196.Foundations.LychrelDigitSums",Q="P196.Direct196Nongrowth.QNineCarryLocalControl";
  const P="P196.Direct196Nongrowth.ElevenFiveFourMirroredNext",E="P196.Direct196Nongrowth.ElevenFiveFourMirroredEightOneIncoming";
  const I="P196.Direct196Nongrowth.ElevenFiveFourMirroredInletCore";
  const scopeKeys=INCOMING4_SPECS.map(s=>s.key);
  check("exact_input_members",eq(Object.keys(z),Object.keys(INCOMING4_EXPECTED_PINS)));
  const inputPins={};
  for(const [key,expected] of Object.entries(INCOMING4_EXPECTED_PINS)){
    check("raw_input:"+key,typeof z[key]==="string"&&samePin(pinText(z[key]),expected),expected);
    inputPins[key]=pinText(z[key]);
  }
  function packet(key,expectedFiles){
    const p=JSON.parse(z[key+"_packet_raw"]);
    check(key+":packet_file_count",Object.keys(p.files).length===expectedFiles,{actual:Object.keys(p.files).length});
    const memberPins={};
    for(const [path,record] of Object.entries(p.files)){
      const raw=typeof record==="string"?record:record.content;
      check(key+":member:"+path,typeof raw==="string"&&typeof record==="object"&&samePin(pinText(raw),record));
      memberPins[path]=pinText(raw);
    }
    return {value:p,memberPins};
  }
  function sourceAuthority(key,p,source,audit,module,endpointCount){
    const r=JSON.parse(z[key+"_review_raw"]),sourcePin=pinText(source),auditPin=pinText(audit);
    check(key+":review_pass_status",/^PASS/.test(r.status),r.status);
    check(key+":review_current_source",samePin(sourcePin,r.source),sourcePin);
    check(key+":review_current_audit",samePin(auditPin,r.audit),auditPin);
    check(key+":review_current_module",r.module===module);
    check(key+":review_check_count",r.check_count===r.checks.length);
    check(key+":review_all_checks_pass",r.checks.every(c=>c.pass===true||c.passed===true));
    if(r.packet)check(key+":review_packet",samePin(inputPins[key+"_packet_raw"],typeof r.packet==="string"?{git_blob:r.packet}:r.packet));
    else check(key+":review_packet",r.target_packet===inputPins[key+"_packet_raw"].git_blob);
    if(r.full_endpoints!==undefined)check(key+":review_full_count",r.full_endpoints===endpointCount);
    return {report:r,pin:inputPins[key+"_review_raw"],reused_check_count:r.check_count,reused_finding_count:r.finding_count??r.findings_count};
  }
  const incoming=[];
  for(const spec of INCOMING4_SPECS){
    const {value:p,memberPins}=packet(spec.key,spec.files),module="P196.Direct196Nongrowth."+spec.short;
    const source=baseZeroBody(p,spec.short+".lean.txt"),audit=baseZeroBody(p,"ImportedAudit.lean.txt");
    const declarations=baseZeroDeclarations(source),publicTheorems=Object.values(declarations).filter(d=>d.kind==="theorem"&&!d.private);
    check(spec.key+":one_public_theorem",publicTheorems.length===1&&publicTheorems[0].name===spec.endpoint);
    const sig=baseZeroSignature(declarations[spec.endpoint]),endpoint=module+"."+spec.endpoint;
    check(spec.key+":public_arity",sig.names.length===spec.arguments,{actual:sig.names.length});
    check(spec.key+":packet_module",p.module===module);
    check(spec.key+":packet_source_pin",samePin(pinText(source),p.source));
    check(spec.key+":packet_audit_pin",samePin(pinText(audit),p.audit));
    check(spec.key+":literal_imports",eq(imports(source),[E]));
    const auth=sourceAuthority(spec.key,p,source,audit,module,1),r=auth.report;
    check(spec.key+":known_review_cardinality",auth.reused_check_count===spec.review_checks&&auth.reused_finding_count===spec.review_findings);
    if(r.endpoints)check(spec.key+":review_endpoint_list",eq(r.endpoints,[endpoint]));
    if(r.public_full_type)check(spec.key+":review_public_type",r.public_full_type===(spec.key==="base3"?sig.declaration:sig.fullType),{representation:spec.key==="base3"?"Existing review includes the exact seven-byte proof delimiter; source type unchanged.":"Existing review stores the exact type without proof delimiter."});
    const firstExample=audit.indexOf("example\n"),firstPrint=audit.indexOf("#print axioms "),lastPrint=audit.lastIndexOf("#print axioms ");
    check(spec.key+":one_example_one_axiom_query",(audit.match(/^example\b/gm)||[]).length===1&&firstPrint===lastPrint&&firstExample>=0);
    const header=audit.slice(0,firstExample),between=audit.slice(firstExample,firstPrint);
    check(spec.key+":canonical_example_separator",between.endsWith("\n\n"));
    const example=between.slice(0,-1);
    check(spec.key+":literal_audit_reconstruction",header+example+"\n#print axioms "+endpoint+"\n"===audit);
    check(spec.key+":audit_imports_own_module",eq(imports(audit),[module]));
    check(spec.key+":audit_uses_reviewed_endpoint",example.includes("("+endpoint+" ")||example.includes("exact "+endpoint+" "));
    check(spec.key+":exact_standard_options",source.includes("set_option maxHeartbeats 4000000")&&audit.includes("set_option maxHeartbeats 4000000")&&source.includes("set_option autoImplicit false")&&audit.includes("set_option autoImplicit false"));
    const metadataPresent=Object.hasOwn(p.files,"ENDPOINTS.json");
    if(metadataPresent){
      const m=JSON.parse(baseZeroBody(p,"ENDPOINTS.json"));
      check(spec.key+":original_metadata",m.module===module&&eq(m.endpoints,[endpoint])&&eq(m.imports,[E])&&m.audit_header===header&&eq(m.type_examples,[example])&&samePin(pinText(source),m.source)&&samePin(pinText(audit),m.audit));
    }else{
      const publicPath="public/"+spec.endpoint+".lean.txt";
      check(spec.key+":original_public_header",baseZeroBody(p,publicPath)===sig.declaration);
    }
    incoming.push({
      order:incoming.length,module,source_packet:inputPins[spec.key+"_packet_raw"],
      source_path:spec.short+".lean.txt",source:pinText(source),audit_path:"ImportedAudit.lean.txt",audit:pinText(audit),
      literal_imports:[E],public_argument_count:sig.names.length,public_argument_names:sig.names,
      endpoints:[endpoint],full_endpoint_count:1,full_public_type:sig.fullType,
      full_audit:audit,derived_audit_projection:{origin:"Lossless projection of the existing raw ImportedAudit; no source/audit edit or mathematical re-review.",audit_layout:"batched",audit_header:header,type_examples:[example],endpoints:[endpoint],rendered_audit:pinText(audit)},
      original_endpoint_metadata_present:metadataPresent,
      independent_source_authority:{blob:auth.pin.git_blob,...auth.pin,status:r.status,reused_check_count:auth.reused_check_count,reused_finding_count:auth.reused_finding_count,reviewer:r.reviewer,source_author:r.source_author??"/root/direct196_frontier"},
      original_packet_file_count:spec.files,original_file_pins:memberPins,
      current_state:"REVIEWED_SOURCE_ONLY_UNCOMPILED_NO_ORIGINAL_RECEIPT",
      actual_candidate:null,actual_run:null,accepted_object:null,accepted_receipt:null
    });
  }
  const physicalControl=JSON.parse(z.physical4_control_raw),physicalReview=JSON.parse(z.physical4_review_raw),transfer=JSON.parse(z.physical4_transfer_manifest_raw),old=JSON.parse(z.physical4_accepted_contexts_raw);
  check("physical4_exact_reviewed_control",samePin(inputPins.physical4_control_raw,physicalReview.prepared_control));
  check("physical4_review_complete_static_pass",physicalReview.status==="PASS_INDEPENDENT_PHYSICAL4_CONTROLLER_STATIC_REVIEW"&&physicalReview.check_count===1295&&physicalReview.finding_count===22&&physicalReview.checks.length===1295&&physicalReview.checks.every(c=>c.pass===true||c.passed===true));
  check("physical4_original_scope",eq(physicalReview.scope,{new_module_count:4,new_endpoint_count:8,new_native_processes:12,old_module_count:3,old_native_processes:0,project_import_closure_count:7}));
  check("physical4_review_transfer_proposal",samePin(physicalReview.proposal,transfer.proposal));
  check("physical4_payload_tree",physicalReview.payload_tree===transfer.payload_tree&&physicalReview.payload_file_count===114);
  check("physical4_old_context_members",eq(Object.keys(physicalControl.dependencies),[F,Q,I])&&eq(old.semantic_order,[F,Q,I]));
  check("physical4_old_identities_exact",eq(physicalControl.dependencies,old.dependencies));
  check("physical4_old_native_zero",physicalControl.dependency_compilations===0&&physicalControl.dependency_replays===0&&old.old_native_processes===0);
  check("physical4_original_order",eq(physicalControl.modules.map(m=>m.module),[P,E,"P196.Direct196Nongrowth.ElevenFiveFourMirroredFourNineInlet","P196.Direct196Nongrowth.ElevenFiveFourMirroredSevenFiveReturn"]));
  check("physical4_original_full8",physicalControl.modules.reduce((n,m)=>n+m.endpoints.length,0)===8&&physicalControl.modules.every(m=>m.endpoints.length===2));
  check("physical4_accepted_contexts_bound",samePin(inputPins.physical4_accepted_contexts_raw,physicalControl.accepted_imports.spec));
  const pending=[];
  const sourceMap={};
  for(const [key,short,module,expectedFiles,upstream,index] of [
    ["p_column","ElevenFiveFourMirroredNext",P,12,Q,0],
    ["eight_one","ElevenFiveFourMirroredEightOneIncoming",E,28,P,1]
  ]){
    const {value:p}=packet(key,expectedFiles),source=baseZeroBody(p,short+".lean.txt"),audit=baseZeroBody(p,"ImportedAudit.lean.txt"),auth=sourceAuthority(key,p,source,audit,module,2),m=physicalControl.modules[index];
    check(key+":exact_literal_import",eq(imports(source),[upstream]));
    check(key+":physical4_source_binding",m.module===module&&m.source_sha256===pinText(source).sha256&&m.source_bytes===pinText(source).bytes&&eq(m.imports,[upstream]));
    check(key+":physical4_audit_binding",m.audit_sha256===pinText(audit).sha256&&m.audit_bytes===pinText(audit).bytes);
    const rendered=m.audit_header+m.type_examples.map(s=>s.endsWith("\n")?s:s+"\n").join("\n")+"\n"+m.endpoints.map(e=>"#print axioms "+e+"\n").join("");
    check(key+":physical4_full_audit_reconstruction",rendered===audit);
    const reviewed=physicalReview.source_bindings.find(x=>x.module===module);
    check(key+":physical4_review_source_binding",!!reviewed&&samePin(pinText(source),reviewed.source)&&samePin(pinText(audit),reviewed.audit)&&reviewed.full_endpoint_count===2);
    sourceMap[module]=source;
    pending.push({module,source_packet:inputPins[key+"_packet_raw"],source:pinText(source),audit:pinText(audit),literal_imports:[upstream],endpoints:m.endpoints,full_endpoint_count:2,independent_source_review:auth.pin,reused_review_check_count:auth.reused_check_count,reused_review_finding_count:auth.reused_finding_count,
      state:"PENDING_GENUINE_PHYSICAL4_ORIGINAL_OUTCOME",physical4_original_index:index,original_validation_mode:index===0?"ORIGINAL_BATCH_CONTEXT":"ORIGINAL_BATCH_CONTEXT_WITH_ACCEPTED_PREFIX",required_earlier_accepted_prefix:physicalControl.modules.slice(0,index).map(x=>({module:x.module,source_sha256:x.source_sha256,audit_sha256:x.audit_sha256,endpoints:x.endpoints,object:null,acceptance:null})),candidate:null,run:null,original_carrier:null,accepted_object:null,accepted_receipt:null});
  }
  const foundation=JSON.parse(z.foundation_origin_raw),qnineApproval=JSON.parse(z.qnine_approval_raw),qnineLedger=JSON.parse(z.qnine_ledger_raw),inletApproval=JSON.parse(z.inlet_approval_raw);
  sourceMap[F]=z.foundation_source_raw;sourceMap[Q]=z.qnine_source_raw;
  check("foundation_exact_original_source",samePin(pinText(sourceMap[F]),foundation.material[".lean"]));
  check("foundation_project_imports_empty",imports(sourceMap[F]).every(x=>!x.startsWith("P196.")));
  check("foundation_control_identity",eq(foundation.accepted_identity,physicalControl.dependencies[F]));
  check("foundation_source_object_trace_original_materials",eq(foundation.material,old.materials[F].material));
  check("qnine_literal_foundation_import",eq(imports(sourceMap[Q]),[F]));
  check("qnine_source_approved_hash",pinText(sourceMap[Q]).sha256===qnineApproval.record.source_sha256&&samePin(pinText(sourceMap[Q]),old.materials[Q].material[".lean"]));
  check("qnine_existing_approval_status",qnineApproval.status==="EXACT_EXISTING_ACCEPTANCE_EXTRACT_NO_REVERIFICATION"&&qnineApproval.record.status==="ACCEPTED_INDEPENDENT_FULL16_ROOT13_BINDINGS_PASS");
  check("qnine_existing_root13",Object.keys(qnineApproval.record.root_checks).length===13&&Object.values(qnineApproval.record.root_checks).every(x=>x===true));
  check("qnine_ledger_pin",samePin(inputPins.qnine_ledger_raw,qnineApproval.record.ledger));
  check("qnine_original_source_object_binding",qnineLedger.accepted_import.expected_source_sha256===qnineApproval.record.source_sha256&&qnineLedger.accepted_import.object.sha256===qnineApproval.record.object_sha256&&qnineLedger.original_object_git_blob===old.materials[Q].material[".olean"].git_blob);
  check("qnine_original_foundation_context",eq(qnineLedger.accepted_import.original_dependencies,{[F]:foundation.accepted_identity}));
  check("qnine_control_source_object_identity",physicalControl.dependencies[Q].source_sha256===qnineApproval.record.source_sha256&&physicalControl.dependencies[Q].object_sha256===qnineApproval.record.object_sha256);
  check("inlet_context_only_existing_approval",inletApproval.entry.status==="ACCEPTED_ORIGINAL_COMPILE_SAME_OBJECT_REPLAY_FULL_TYPE_AXIOM_AUDIT"&&inletApproval.entry.module===I&&inletApproval.entry.source_sha256===physicalControl.dependencies[I].source_sha256&&inletApproval.entry.object_sha256===physicalControl.dependencies[I].object_sha256);
  for(const row of incoming)sourceMap[row.module]=baseZeroBody(JSON.parse(z[INCOMING4_SPECS[row.order].key+"_packet_raw"]),row.source_path);
  const graph=Object.fromEntries(Object.entries(sourceMap).map(([module,source])=>[module,imports(source).filter(x=>x.startsWith("P196."))]));
  check("exact_semantic_project_graph_nodes",Object.keys(graph).length===8);
  for(const row of incoming)check("incoming_no_new_to_new_edge:"+row.module,eq(graph[row.module],[E]));
  const order=[],visiting=new Set(),visited=new Set();
  function visit(module){
    if(visited.has(module))return;
    if(visiting.has(module))throw Error("Import cycle "+module);
    if(!Object.hasOwn(graph,module))throw Error("Missing semantic supplier "+module);
    visiting.add(module);for(const dep of graph[module])visit(dep);visiting.delete(module);visited.add(module);order.push(module);
  }
  for(const row of incoming)visit(row.module);
  const targetModules=incoming.map(r=>r.module),semanticOld=order.filter(x=>!targetModules.includes(x));
  check("minimal_old_semantic_closure",eq(semanticOld,[F,Q,P,E]));
  check("semantic_closure8",order.length===8);
  check("inlet_not_semantic",!order.includes(I));
  check("other_physical4_targets_not_semantic",physicalControl.modules.slice(2).every(m=>!order.includes(m.module)));
  const findings=[
    "This is a bounded source-authority/import inventory. It freezes no executable controller, workflow, new branch, native run, or acceptance.",
    "The exact order is bounded Base4–9, Base2, Base3, Base0 incoming. Each has one full endpoint; argument counts are 33,31,31,31. Historical full31 wording denotes arguments, not endpoint count.",
    "All four source/audit byte strings are unchanged and bound to existing complete independent source reviews. No arithmetic proof or source review is repeated.",
    "All four literal project imports are exactly ElevenFiveFourMirroredEightOneIncoming. Copied Base2/Base3 helper provenance creates no Lean import edge among the four targets.",
    "The minimal semantic old project closure is Foundation, QNineCarryLocalControl, MirroredNext, MirroredEightOneIncoming.",
    "Foundation and QNine are genuinely accepted suppliers with exact existing source/object material and original approval context. Their existing proofs are copied only, with zero old native stages.",
    "MirroredNext and MirroredEightOneIncoming remain pending genuine Physical4 original outcomes in this inventory. Source review and controller review do not create accepted objects.",
    "Physical4's original old context contains Foundation, QNine, and InletCore. Future restoration must validate all three original identities even though InletCore is not a semantic import of these new sources.",
    "MirroredNext is original Physical4 index0. MirroredEightOneIncoming is index1 and requires exact original accepted-prefix validation for index0. Later Physical4 failures must not erase a genuinely accepted earlier prefix.",
    "The expected semantic planning scope is four new modules, four complete endpoint audits, twelve new native stages, four old semantic modules, zero old native stages, and eight semantic project modules.",
    "If a future restorer materializes InletCore in the proof workspace, it must separately count one restoration-only module: five staged old modules and nine staged project modules. Such staging is not frozen here.",
    "No receipt, candidate, carrier, run, or object identifier is invented for either pending supplier. Those fields remain null.",
    "The first three source packets contain literal full audits but no ENDPOINTS.json. Their audit projections are lossless derived inventory data; no original metadata file is falsely claimed.",
    "The complete original Physical4 control and accepted-context specification are retained, including same-object and runtime/cap identity requirements for future original receipt validation.",
    "The other two Physical4 targets, FourNineInlet and SevenFiveReturn, are outside the incoming four's semantic import closure. No target is silently added.",
    "Reviewed Base0 guarded-return successor601b, GuardedBase2/Base3 compositions, and whole-parent consumers are outside this inventory.",
    "All project closure counts exclude the unchanged Std/toolchain runtime closure.",
    "Root exclusively obtains original Physical4 outcomes and approves any future executable controller. No provider-original request or ref mutation occurs here."
  ];
  const existingSuppliers=[
    {module:F,state:"GENUINELY_ACCEPTED_REUSE_ONLY",literal_project_imports:graph[F],source:pinText(sourceMap[F]),accepted_identity:foundation.accepted_identity,original_material:foundation.material,authority:inputPins.foundation_origin_raw,root_acceptance_checkpoint:foundation.root_acceptance_checkpoint,original_intake_report:foundation.original_intake_report,binary_readback_repeated:false},
    {module:Q,state:"GENUINELY_ACCEPTED_REUSE_ONLY",literal_project_imports:graph[Q],source:pinText(sourceMap[Q]),accepted_identity:physicalControl.dependencies[Q],original_material:old.materials[Q].material,root_approval:inputPins.qnine_approval_raw,original_ledger:inputPins.qnine_ledger_raw,original_carrier:qnineApproval.record.carrier,original_run:qnineApproval.record.run,original_old_context:qnineLedger.accepted_import.original_dependencies,original_trace_status:"No QNine trace is required by the exact original accepted descriptor; none is invented.",binary_readback_repeated:false}
  ];
  return {
    schema:"p196-incoming-four-authority-import-inventory-v1",
    status:"SOURCE_AUTHORITY_INVENTORY_WAITING_PHYSICAL4_ORIGINAL_OUTCOMES",
    inventory_author:"/root/verification_route",delegated_by:"/root",
    task_kind:"READ_ONLY_SOURCE_AUTHORITY_AND_IMPORT_PLANNING_NO_MATHEMATICAL_REPROOF",
    repository:"taco-jpg/p196-algorithm",
    exact_scope:{new_module_count:4,full_endpoint_count:4,planned_new_native_stages:12,semantic_old_module_count:4,old_native_stages:0,semantic_project_closure_count:8},
    ready_executable_controller:false,candidate:null,branch:null,workflow:null,
    ordered_targets:incoming,semantic_import_graph:graph,semantic_topological_order:order,
    existing_accepted_semantic_suppliers:existingSuppliers,
    pending_semantic_suppliers:pending,
    original_context_validation:{
      physical4_control:inputPins.physical4_control_raw,
      physical4_controller_transfer:inputPins.physical4_transfer_manifest_raw,
      physical4_complete_proposal:transfer.proposal,
      physical4_independent_controller_review:inputPins.physical4_review_raw,
      independent_review_scope:"Static controller review only; no theorem acceptance or original receipt is claimed.",
      original_module_order:physicalControl.modules.map(m=>m.module),
      original_full_endpoint_counts:physicalControl.modules.map(m=>m.endpoints.length),
      original_old_dependencies:physicalControl.dependencies,
      original_accepted_context_spec:inputPins.physical4_accepted_contexts_raw,
      validation_only_relative_to_new_semantic_imports:[{module:I,reason:"Member of the original Physical4 dependency context; not a semantic import of any incoming target.",accepted_identity:physicalControl.dependencies[I],original_material:old.materials[I].material,root_approval:inputPins.inlet_approval_raw}],
      required_modes:pending.map(p=>({module:p.module,index:p.physical4_original_index,mode:p.original_validation_mode,accepted_prefix:p.required_earlier_accepted_prefix})),
      must_bind_from_original_outcomes:["actual candidate and run/attempt/carrier","exact original prepared/run control values and member pins","all three original old identities","source/full-audit/endpoints/expanded types","compile/replay/audit records and logs","same original object across all three stages","standard axioms and unchanged caps/runtime","index0 acceptance and exact object as index1 prefix"],
      source_only_planned_staging:{semantic_old:4,semantic_closure:8,restoration_only_module_count_if_materialized:1,staged_old_if_materialized:5,staged_closure_if_materialized:9,decision:"Not frozen; original-context validation cannot be omitted regardless of staging."}
    },
    readiness_blockers:[
      {supplier:P,required:"Root-validated genuine Physical4 index0 original receipt and exact original object.",resolved:false},
      {supplier:E,required:"Root-validated genuine Physical4 index1 original receipt, exact original object, and index0 accepted-prefix binding.",resolved:false},
      {controller:"incoming-four",required:"Separate complete executable controller after both suppliers are actually accepted; independent controller review and Root activation remain future work.",resolved:false}
    ],
    excluded_from_current_scope:["ElevenFiveFourMirroredFourNineInlet","ElevenFiveFourMirroredSevenFiveReturn","ElevenFiveFourMirroredBaseZeroReturn","GuardedBaseTwo composition","GuardedBaseThree composition","whole-parent consumers","new Physical4 or accepted-source reruns"],
    source_modified:false,audit_modified:false,source_reviews_reused:true,mathematical_reproof_performed:false,
    check_count:checks.length,checks,all_checks_pass:checks.every(c=>c.pass),
    finding_count:findings.length,findings,
    execution:{JavaScript_data_inventory:true,host_executions:0,Lean_executions:0,checker_executions:0,old_native_executions:0,provider_original_acquisitions:0,ref_mutations:0,new_controller_freezes:0,new_workflows:0,canonical_acceptance_changes:0},
    inventory_harness_history:INCOMING4_HARNESS_HISTORY,
    reproducibility:{program:pinText(currentProgramRaw),inputs:pinText(inputsRaw),input_pins:inputPins,entrypoint:"inventoryIncomingFamilies(inputsRaw,currentProgramRaw)"},
    limitations:["Pending status is the latest evidence available to this inventory author; it is not a fresh provider/run query.","Existing accepted approval and material identities are reused without downloading or replaying their binary objects.","The program hashes/parses stored data and source declarations; it invokes no Lean/Python/controller or mathematical solver."]
  };
}
