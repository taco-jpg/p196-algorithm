function U(s){const a=[];for(const ch of s){let c=ch.codePointAt(0);if(c<128)a.push(c);else if(c<2048)a.push(192|(c>>6),128|(c&63));else if(c<65536)a.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else a.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return a;}
function pad(a){const n=a.length,b=a.slice();b.push(128);while(b.length%64!==56)b.push(0);const hi=Math.floor(n/0x20000000),lo=(n*8)>>>0;for(const x of [hi,lo])b.push(x>>>24,(x>>>16)&255,(x>>>8)&255,x&255);return b;}
const hex=x=>(x>>>0).toString(16).padStart(8,"0"),rot=(x,n)=>((x<<n)|(x>>>(32-n)))>>>0,rr=(x,n)=>((x>>>n)|(x<<(32-n)))>>>0;
function S1(a){const b=pad(a),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],w=new Uint32Array(80);for(let p=0;p<b.length;p+=64){for(let j=0;j<16;j++)w[j]=((b[p+4*j]<<24)|(b[p+4*j+1]<<16)|(b[p+4*j+2]<<8)|b[p+4*j+3])>>>0;for(let j=16;j<80;j++)w[j]=rot(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let[a,c,d,e,f]=h;for(let j=0;j<80;j++){const g=j<20?((c&d)|(~c&e)):j<40?(c^d^e):j<60?((c&d)|(c&e)|(d&e)):(c^d^e),k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6,t=(rot(a,5)+g+f+k+w[j])>>>0;f=e;e=d;d=rot(c,30);c=a;a=t;}for(const[j,x]of[a,c,d,e,f].entries())h[j]=(h[j]+x)>>>0;}return h.map(hex).join("");}

const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
function S256(a){const b=pad(a),h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],w=new Uint32Array(64);for(let p=0;p<b.length;p+=64){for(let j=0;j<16;j++)w[j]=((b[p+4*j]<<24)|(b[p+4*j+1]<<16)|(b[p+4*j+2]<<8)|b[p+4*j+3])>>>0;for(let j=16;j<64;j++){const x=w[j-15],y=w[j-2];w[j]=(w[j-16]+(rr(x,7)^rr(x,18)^(x>>>3))+w[j-7]+(rr(y,17)^rr(y,19)^(y>>>10)))>>>0;}let[a,c,d,e,f,g,i,j]=h;for(let n=0;n<64;n++){const t1=(j+(rr(f,6)^rr(f,11)^rr(f,25))+((f&g)^(~f&i))+K[n]+w[n])>>>0,t2=((rr(a,2)^rr(a,13)^rr(a,22))+((a&c)^(a&d)^(c&d)))>>>0;j=i;i=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=a;a=(t1+t2)>>>0;}for(const[n,x]of[a,c,d,e,f,g,i,j].entries())h[n]=(h[n]+x)>>>0;}return h.map(hex).join("");}
const HC=new Map();function H(s){if(HC.has(s))return HC.get(s);const b=U(s),r={bytes:b.length,sha256:S256(b),git_blob:S1(U("blob "+b.length+"\0").concat(b))};HC.set(s,r);return r;}



export function checkTask41PreflightRepair(oldSource,currentSource,audit,oldApi,currentApi,frames,H){
 const checks=[];function check(name,value){checks.push({name,pass:!!value});if(!value)throw Error(name);}
 const equal=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
 check("original_source_exact",equal(H(oldSource),oldApi.source_pin));
 check("current_source_exact",equal(H(currentSource),currentApi.source_pin));
 check("original_audit_exact",equal(H(audit),oldApi.audit_pin));
 check("four_exact_frames",frames.length===4);
 let forward=oldSource;for(const f of frames){check("unique_before_"+f.label,forward.split(f.before).length===2);forward=forward.replace(f.before,f.after);}
 check("whole_forward",forward===currentSource);
 let inverse=currentSource;for(const f of [...frames].reverse()){check("unique_after_"+f.label,inverse.split(f.after).length===2);inverse=inverse.replace(f.after,f.before);}
 check("whole_inverse",inverse===oldSource);
 const commandLines=s=>s.split("\n").filter(x=>/^(import |open |set_option |#print axioms )/.test(x));
 check("imports_options_opens_audits_literal",equal(commandLines(oldSource),commandLines(currentSource)));
 const declarations=s=>{const re=/^(?:private )?(?:theorem|def) ([A-Za-z0-9_]+)/gm,ms=[...s.matchAll(re)];return ms.map((m,i)=>{const end=i+1<ms.length?ms[i+1].index:s.indexOf("\nend ",m.index);const body=s.slice(m.index,end);return {name:m[1],body,header:body.slice(0,body.indexOf(":="))};});};
 const before=declarations(oldSource),after=declarations(currentSource);
 check("declaration_names_order_literal",equal(before.map(x=>x.name),after.map(x=>x.name)));
 const changed=[];for(let i=0;i<before.length;i++){check("header_literal_"+before[i].name,before[i].header===after[i].header);if(before[i].body!==after[i].body)changed.push(before[i].name);}
 check("only_expected_four_bodies_changed",equal(changed,["incoming_ten_thirteen_seven_nine_profile","incoming_five_six_thirteen_fourteen_profile","incoming_two_thirteen_six_seven_profile","actual196_ten_four_seventeen_one_low_second_frontier"]));
 check("main_impossibility_body_literal",before.find(x=>x.name==="actual196_ten_thirteen_seven_nine_impossible").body===after.find(x=>x.name==="actual196_ten_thirteen_seven_nine_impossible").body);
 for(const key of ["module","endpoints","explicit_imported_types","full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts","raw_public_type_pins","audit_pin","imports"])check("complete_api_"+key,equal(oldApi[key],currentApi[key]));
 for(const ep of currentApi.endpoints){const name=ep.split(".").pop(),start=currentSource.indexOf("theorem "+name)+"theorem ".length+name.length,end=currentSource.indexOf(":=",start),raw=currentSource.slice(start,end);check("current_raw_type_"+name,raw===currentApi.raw_public_types[ep]);check("current_raw_pin_"+name,equal(H(raw),currentApi.raw_public_type_pins[ep]));}
 check("no_by_contra",!/\bby_contra\b/.test(currentSource));
 check("four_explicit_case_splits",(currentSource.match(/by_cases hn :/g)||[]).length===4);
 check("four_explicit_false_eliminations",(currentSource.match(/exact False\.elim \(/g)||[]).length===4);
 check("no_unsafe_proof_commands",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(currentSource));
 return {schema:"p196-task41-preflight-source-check-v1",checks_passed:checks.length,checks_failed:0,checks,declarations:before.length,unchanged_complete_bodies:before.length-changed.length,changed_declarations:changed,native_acceptance:false};
}
export function reproduceTask41PreflightRepair(originalSource,currentSource,audit,originalApi,currentApi,frames){ return checkTask41PreflightRepair(originalSource,currentSource,audit,originalApi,currentApi,frames,H); }
