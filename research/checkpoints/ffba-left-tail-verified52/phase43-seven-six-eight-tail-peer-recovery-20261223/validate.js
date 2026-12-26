function bytesOf(s){const a=[];for(const ch of s){const n=ch.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a;}
function padded(s){const a=bytesOf(s),n=a.length;a.push(128);while(a.length%64!==56)a.push(0);const hi=Math.floor(n/0x20000000),lo=(n*8)>>>0;for(let j=3;j>=0;j--)a.push((hi>>>(8*j))&255);for(let j=3;j>=0;j--)a.push((lo>>>(8*j))&255);return a;}
function sha256(s){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],a=padded(s),R=(x,n)=>(x>>>n)|(x<<(32-n));for(let o=0;o<a.length;o+=64){const w=[];for(let j=0;j<16;j++)w[j]=((a[o+4*j]<<24)|(a[o+4*j+1]<<16)|(a[o+4*j+2]<<8)|a[o+4*j+3])|0;for(let j=16;j<64;j++){const x=w[j-15],y=w[j-2];w[j]=(w[j-16]+(R(x,7)^R(x,18)^(x>>>3))+w[j-7]+(R(y,17)^R(y,19)^(y>>>10)))|0;}let [A,B,C,D,E,F,G,J]=H;for(let j=0;j<64;j++){const t1=(J+(R(E,6)^R(E,11)^R(E,25))+((E&F)^(~E&G))+K[j]+w[j])|0,t2=((R(A,2)^R(A,13)^R(A,22))+((A&B)^(A&C)^(B&C)))|0;J=G;G=F;F=E;E=(D+t1)|0;D=C;C=B;B=A;A=(t1+t2)|0;}const z=[A,B,C,D,E,F,G,J];for(let j=0;j<8;j++)H[j]=(H[j]+z[j])|0;}return H.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1(s){const a=padded(s),H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],R=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<a.length;o+=64){const w=[];for(let j=0;j<16;j++)w[j]=((a[o+4*j]<<24)|(a[o+4*j+1]<<16)|(a[o+4*j+2]<<8)|a[o+4*j+3])|0;for(let j=16;j<80;j++)w[j]=R(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let[A,B,C,D,E]=H;for(let j=0;j<80;j++){let f,k;if(j<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(j<40){f=B^C^D;k=0x6ed9eba1;}else if(j<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}const t=(R(A,5)+f+E+k+w[j])|0;E=D;D=C;C=R(B,30);B=A;A=t;}const z=[A,B,C,D,E];for(let j=0;j<5;j++)H[j]=(H[j]+z[j])|0;}return H.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function gitBlob(s){return sha1("blob "+bytesOf(s).length+"\0"+s);}

function validateClassificationRecovery(authorText, subjectText, H) {
 const author=JSON.parse(authorText),f=author.files,checks=[];
 const check=(id,condition,detail=null)=>checks.push({id,pass:!!condition,detail});
 const compact=s=>s.replace(/\s+/g,"");
 function unwrap(s){s=compact(s);for(;;){if(!s.startsWith("(")||!s.endsWith(")"))return s;let d=0,whole=true;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(d===0&&i!==s.length-1){whole=false;break;}}if(!whole)return s;s=s.slice(1,-1);}}
 function splitAnd(s){s=unwrap(s);let p=0,b=0;for(let i=0;i<s.length;i++){if(s[i]==="(")p++;if(s[i]===")")p--;if(s[i]==="[")b++;if(s[i]==="]")b--;if(s[i]==="∧"&&p===0&&b===0)return [s.slice(0,i),s.slice(i+1)];}return null;}
 function project(s,path){for(const bit of path){const a=splitAnd(s);if(!a)throw Error("Projection lacks conjunction: "+s);s=a[bit-1];}return unwrap(s);}
 function result(header){const i=header.lastIndexOf(" :\n");if(i<0)throw Error("Missing result delimiter");return header.slice(i+3).replace(/\s*:=\s*$/,"");}
 const sid=JSON.parse(f["source_identity.json"]),decl=JSON.parse(f["new_declarations.json"]),contracts=JSON.parse(f["project_contracts.json"]),suppliers=JSON.parse(f["supplier_bindings.json"]),std=JSON.parse(f["standard_contracts.json"]),parents=JSON.parse(f["parent_retention.json"]);
 check("author_map_sha256",H.sha256(authorText)==="16290186b73ae69486e98cda4ec38b5ce1416fbec08cbbbbdc048f8f2dd48437");
 check("author_map_git",H.gitBlob(authorText)==="c40dd9350ba9316957baf934844a35238265099a");
 check("author_map_bytes",H.bytesOf(authorText).length===493639);
 check("subject_exact_author",subjectText===f["RootEightPhaseFortyThreeSevenSixEightClassification.lean"]);
 check("subject_sha256",H.sha256(subjectText)===sid.sha256);
 check("subject_bytes",H.bytesOf(subjectText).length===sid.bytes);
 check("subject_git",H.gitBlob(subjectText)===sid.git_blob_computed);
 for(const row of JSON.parse(f["MANIFEST.json"]).files){
  const txt=f[row.path];
  check("manifest_text:"+row.path,typeof txt==="string");
  check("manifest_sha:"+row.path,H.sha256(txt)===row.sha256);
  check("manifest_bytes:"+row.path,H.bytesOf(txt).length===row.bytes);
  check("manifest_git:"+row.path,H.gitBlob(txt)===row.git_blob_computed);
 }
 check("author_file_count",Object.keys(f).length===23);
 check("supplier_count",suppliers.length===11);
 for(const row of suppliers){
  const txt=f[row.path];
  check("supplier:"+row.module,H.sha256(txt)===row.sha256&&H.gitBlob(txt)===row.git_blob_computed&&H.bytesOf(txt).length===row.bytes);
 }
 check("contract_count",contracts.length===16);
 for(const c of contracts){
  check("project_contract:"+c.name,H.sha256(c.contract)===c.contract_sha256&&f[c.supplier.path].includes(c.contract.trimEnd()));
 }
 check("standard_count",std.length===6);
 for(const c of std){
  const full=f[c.full_source_packet_path];
  check("standard_source:"+c.qualified_name,H.sha256(full)===c.source_sha256&&H.gitBlob(full)===(c.source_git_blob||JSON.parse(f["MANIFEST.json"]).files.find(x=>x.path===c.full_source_packet_path).git_blob_computed));
  check("standard_contract:"+c.qualified_name,H.sha256(c.text)===c.sha256&&full.includes(c.text));
 }
 check("theorem_count",decl.theorems.length===4);
 check("definition_count",decl.definitions.length===3);
 check("exact_audit_count",(subjectText.match(/^#print axioms /gm)||[]).length===4);
 check("no_new_macro",!/^macro /m.test(subjectText));
 check("no_sorry_admit_native_decide",!/\b(sorry|admit|native_decide)\b/.test(subjectText));
 for(const d of decl.theorems){
  check("new_header:"+d.name,subjectText.includes(d.header));
  check("new_body:"+d.name,subjectText.includes(d.body.trimEnd()));
 }
 for(const d of decl.definitions)check("new_definition:"+d.name,subjectText.includes(d.definition));
 const contract=name=>contracts.find(x=>x.name===name).contract;
 for(const [child,parent] of [
  ["returning_phase43_seven_six_eight","returning_phase43_seven_seven_sixty_refined"],
  ["returning_phase12_two_second9_seven_six_eight","returning_phase12_two_second9_seven_seven_sixty_refined"]
 ]){
  const h=decl.theorems.find(x=>x.name.endsWith("."+child)).header;
  check("complete_parent:"+child,project(result(h),[1])===unwrap(result(contract(parent))));
  check("universal_second:"+child,project(result(h),[2,1])==="UniversalSevenNoNineTraceQ");
  const p=result(contract(parent));
  check("projection_head7:"+child,project(p,[1,1,1,1,2])==="(Q49).headD0=7");
  check("projection_earlier:"+child,project(p,[1,1,1,2])==="SevenSevenEarlierTraceQ");
  check("projection_sameJ:"+child,project(p,[1,1,2])==="SevenSevenSameJTraceQ");
  check("projection_sixty:"+child,project(p,[2])==="SevenSevenSixtyRefinedQ"&&project(contract("SevenSevenSixtyRefined").split(":=")[1],[2,2])==="ThreeSixtySourceTraceQ");
 }
 const u=decl.definitions.find(x=>x.name==="UniversalSevenNoNineTrace").definition.split(":=")[1];
 check("complete_universal_alias",unwrap(u)===unwrap(result(contract("returning_phase49_seven_nine_exclusion"))));
 const six=contract("SevenSixZeroFollowingTrace").split(":=")[1];
 check("six_actual_reverse_projection",project(six,[2])==="exitCarry(Q49).tail.tail.reverse0=0");
 check("six_refined_projection",project(six,[1,2])==="SevenSixRefinedFactsQ");
 check("six_actual_W_projection",project(contract("SevenSixRefinedFacts").split(":=")[1],[1])==="(Q45).tail.tail.headD0=7");
 const eight=contract("SevenEightOpeningFacts").split(":=")[1];
 check("eight_actual_W_projection",project(eight,[1])==="(Q45).tail.tail.headD0=5");
 check("eight_actual_reverse_projection",project(eight,Array(10).fill(2))==="exitCarry(Q49).tail.tail.reverse0=1");
 check("literal_five_late_rows",compact(contract("ThreeSixtyPhase50Rows")).includes("(z=4∧r=0∧x=8∧j=14∧c=1)∨(z=6∧r=0∧x=12∧j=9∧c=1)∨(z=6∧r=1∧x=13∧j=10∧c=1)∨(z=8∧r=1∧x=17∧j=14∧c=1)∨(z=9∧r=0∧x=18∧j=15∧c=0)"));
 check("phase12_original_hypotheses",subjectText.includes("(P : List Nat) (hrow12 : Q 12=P++[2])")&&subjectText.includes("(h9 : (Q 33).tail.headD 0=9)"));
 return {schema:"p196-classification-tail-cloud-recovery-validation/v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks,scope:"Exact text, digest, interface and conjunction projection checks only; no Lean execution or accepted-proof replay."};
}

