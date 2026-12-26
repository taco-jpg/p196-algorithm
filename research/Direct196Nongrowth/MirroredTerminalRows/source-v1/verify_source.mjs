
function utf8(s){let n=0;for(const c of s){const x=c.codePointAt(0);n+=x<128?1:x<2048?2:x<65536?3:4;}const a=new Uint8Array(n);let i=0;for(const c of s){const x=c.codePointAt(0);if(x<128)a[i++]=x;else if(x<2048){a[i++]=192|(x>>6);a[i++]=128|(x&63);}else if(x<65536){a[i++]=224|(x>>12);a[i++]=128|((x>>6)&63);a[i++]=128|(x&63);}else{a[i++]=240|(x>>18);a[i++]=128|((x>>12)&63);a[i++]=128|((x>>6)&63);a[i++]=128|(x&63);}}return a;}
function b64decode(s){const tab="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];let n=0,b=0;for(const c of s){const v=tab.indexOf(c);if(v<0)continue;n=(n<<6)|v;b+=6;if(b>=8){b-=8;a.push((n>>b)&255);}}return a;}
function padded(a){const n=a.length,z=new Uint8Array(Math.ceil((n+9)/64)*64);z.set(a);z[n]=128;const h=Math.floor(n/536870912),l=(n*8)>>>0;for(let i=0;i<4;i++){z[z.length-8+i]=(h>>>((3-i)*8))&255;z[z.length-4+i]=(l>>>((3-i)*8))&255;}return z;}
const hex32=n=>(n>>>0).toString(16).padStart(8,"0"),rotr=(n,k)=>(n>>>k)|(n<<(32-k));
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const z=padded(a);for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+4*i]<<24)|(z[o+4*i+1]<<16)|(z[o+4*i+2]<<8)|z[o+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))|0;}let [a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}H=H.map((v,i)=>(v+[a,b,c,d,e,f,g,h][i])|0);}return H.map(hex32).join("");}
function sha1(a){let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const z=padded(a),rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+i*4]<<24)|(z[o+i*4+1]<<16)|(z[o+i*4+2]<<8)|z[o+i*4+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=H;for(let i=0;i<80;i++){const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,t=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}H=H.map((x,i)=>(x+[a,b,c,d,e][i])|0);}return H.map(hex32).join("");}
function gitBlob(a){const h=utf8("blob "+a.length+"\0"),b=new Uint8Array(h.length+a.length);b.set(h);b.set(a,h.length);return sha1(b);}
function raw(result){const r=result.structuredContent||result;return r.encoding==="base64"?b64decode(r.content):utf8(r.content);}
function pin(s){const a=utf8(s);return{bytes:a.length,sha256:sha256(a),git_blob:gitBlob(a)};}
function canon(x){if(Array.isArray(x))return"["+x.map(canon).join(",")+"]";if(x&&typeof x==="object")return"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";return JSON.stringify(x);}
function eq(a,b,l){if(canon(a)!==canon(b))throw Error("Mismatch: "+l);}
function check(v,l){if(!v)throw Error("Check failed: "+l);}

function build(c) {
  const copies=Object.values(c.copied).map(v=>v.trimEnd()).join("\n\n")+"\n\n";
  const d=c.public;
  const source=c.header+copies+c.private_upper+"\ntheorem "+d.name+"\n"+d.arguments+" :\n"+d.goal+" := by\n"+d.proof+"\n#print axioms "+d.name+"\n\nend "+c.module+"\n";
  const audit=c.audit_header+c.type_example+"\n#print axioms "+c.endpoint+"\n";
  return {source,audit};
}

export function verify(files){
 const c=JSON.parse(files["CONSTRUCTION.json"]),m=JSON.parse(files["ENDPOINTS.json"]),p=JSON.parse(files["PROVENANCE.json"]),checks=[];
 const add=(name,pass,detail={})=>{checks.push({name,pass:!!pass,...detail});if(!pass)throw Error(name);};
 const b=build(c),s=files["ElevenFiveFourMirroredTerminalRows.lean.txt"],a=files["ImportedAudit.lean.txt"],old=files["context/AcceptedE17R3.lean.txt"];
 add("source_reproduced",b.source===s);add("audit_reproduced",b.audit===a);
 add("source_pin",canon(pin(s))===canon(c.source));add("audit_pin",canon(pin(a))===canon(c.audit));
 add("exact_accepted_source",pin(old).git_blob==="1759466e0858008f23e6d2e4315880c19ca0e60d");
 add("exact_accepted_audit",pin(files["context/AcceptedE17R3.ImportedAudit.lean.txt"]).git_blob==="cceb8c735315aa47574dbf707e2c315db7d849d6");
 add("exact_original_acceptance",pin(files["context/AcceptedE17R3.ROOT_ACCEPTANCE.json"]).git_blob==="f93b69f1ed46931473590e7d7ee4aa929a54ff2d");
 for(const [name,raw]of Object.entries(c.copied)){
  add("accepted_literal_copy:"+name,old.includes(raw)&&files["copied/"+name+".lean.txt"]===raw);
  add("source_literal_body:"+name,s.includes(raw.trimEnd()+"\n\n"));
 }
 add("only_original_accepted_module_import",(s.match(/^import .+$/gm)||[]).join("\n")==="import P196.Direct196Nongrowth.ElevenFiveFourMirroredSeventeenNineIncoming");
 add("existing_predicate_namespace_open",s.includes("open P196.Direct196Nongrowth.ElevenFiveFourMirroredSeventeenNineIncoming\n"));
 add("no_duplicate_seven_row_definition",!/^def MirroredSeventeenRows/m.test(s));
 add("public_14_actual_arguments",c.public.call_arguments.split(" ").length===14);
 add("no_public_scalar_bit_arguments",!/\((?:eta|theta|phi|x|tl|rl|ul)\b/.test(c.public.arguments));
 add("no_public_upper_premise",!c.public.arguments.includes("hUpper"));
 add("no_public_A_E_history",!/\b(?:E|A|hag|heg|hae|heu)\b/.test(c.public.arguments));
 add("actual_T_admissibility",c.private_upper.includes("NormalizationBridge.admissible_next u L hu"));
 add("actual_T_back_equation",c.private_upper.includes("back_equation T L k hTAdm hk"));
 add("actual_forward_carry_bound",c.private_upper.includes("carry_bounded u L hu.2.2.1 (k+1) (Nat.succ_le_of_lt hk)"));
 add("actual_nongrowth_column",c.private_upper.includes("next_column_no_overflow u L k hk hu.2.2.2.1 hU0"));
 add("upper14_derived",c.private_upper.includes("y+10*(next+1)=2*x+inner")&&c.public.proof.includes("actual_mirrored_input_upper u L k hu hk hU0 hUL hUB hTB"));
 add("existing_upper16_discharged",c.public.proof.includes("Nat.le_trans hUpper (by decide : (14 : Nat)≤16)"));
 add("existing_whole_table_returned",c.public.proof.includes("exact ⟨hUpper,hExisting⟩"));
 add("whole_values_and_conditional_cover",c.public.goal.includes("u k=9 ∨ u k=12 ∨ u k=13 ∨ u k=14")&&c.public.goal.includes("Q k=9 ∨ Q k=10 ∨ Q k=11 ∨ Q k=14"));
 add("full_audit_predicate_expansion",!c.expanded_goal.includes("MirroredSeventeenRows")&&(c.expanded_goal.match(/carry u \(L-\(k\+1\)\)/g)||[]).length===7);
 add("full1_example",(a.match(/^example$/gm)||[]).length===1);
 add("full1_axiom_query",(a.match(/^#print axioms /gm)||[]).length===1&&(s.match(/^#print axioms /gm)||[]).length===1);
 add("native_audit_renderer",m.audit_header+m.type_examples.join("\n")+"\n"+m.endpoints.map(x=>"#print axioms "+x).join("\n")+"\n"===a);
 add("trimmed_audit_renderer",m.audit_header+m.type_examples.map(x=>x.trimEnd()).join("\n\n")+"\n\n"+m.endpoints.map(x=>"#print axioms "+x).join("\n")+"\n"===a);
 add("no_holes_custom_axioms",!/\b(?:sorry|admit)\b|^\s*axiom\s/m.test(s));
 add("no_new_enumeration",p.new_scalar_enumeration===false);
 add("source_only_status",m.status==="SOURCE_ONLY_UNCOMPILED"&&p.execution.native===0);
 return{schema:"p196-terminal-row-bridge-author-checks-v1",status:"PASS_SOURCE_STATIC_ONLY",checks:checks.length,results:checks,source:pin(s),audit:pin(a),native_executions:0};
}
