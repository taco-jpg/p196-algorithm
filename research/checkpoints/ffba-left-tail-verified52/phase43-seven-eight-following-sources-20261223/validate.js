function bytesOf(s){const a=[];for(const ch of s){const n=ch.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a;}
function padded(s){const a=bytesOf(s),n=a.length;a.push(128);while(a.length%64!==56)a.push(0);const hi=Math.floor(n/0x20000000),lo=(n*8)>>>0;for(let j=3;j>=0;j--)a.push((hi>>>(8*j))&255);for(let j=3;j>=0;j--)a.push((lo>>>(8*j))&255);return a;}
function sha256(s){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],a=padded(s),R=(x,n)=>(x>>>n)|(x<<(32-n));for(let o=0;o<a.length;o+=64){const w=[];for(let j=0;j<16;j++)w[j]=((a[o+4*j]<<24)|(a[o+4*j+1]<<16)|(a[o+4*j+2]<<8)|a[o+4*j+3])|0;for(let j=16;j<64;j++){const x=w[j-15],y=w[j-2];w[j]=(w[j-16]+(R(x,7)^R(x,18)^(x>>>3))+w[j-7]+(R(y,17)^R(y,19)^(y>>>10)))|0;}let [A,B,C,D,E,F,G,J]=H;for(let j=0;j<64;j++){const t1=(J+(R(E,6)^R(E,11)^R(E,25))+((E&F)^(~E&G))+K[j]+w[j])|0,t2=((R(A,2)^R(A,13)^R(A,22))+((A&B)^(A&C)^(B&C)))|0;J=G;G=F;F=E;E=(D+t1)|0;D=C;C=B;B=A;A=(t1+t2)|0;}const z=[A,B,C,D,E,F,G,J];for(let j=0;j<8;j++)H[j]=(H[j]+z[j])|0;}return H.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1(s){const a=padded(s),H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],R=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<a.length;o+=64){const w=[];for(let j=0;j<16;j++)w[j]=((a[o+4*j]<<24)|(a[o+4*j+1]<<16)|(a[o+4*j+2]<<8)|a[o+4*j+3])|0;for(let j=16;j<80;j++)w[j]=R(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let[A,B,C,D,E]=H;for(let j=0;j<80;j++){let f,k;if(j<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(j<40){f=B^C^D;k=0x6ed9eba1;}else if(j<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}const t=(R(A,5)+f+E+k+w[j])|0;E=D;D=C;C=R(B,30);B=A;A=t;}const z=[A,B,C,D,E];for(let j=0;j<5;j++)H[j]=(H[j]+z[j])|0;}return H.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function gitBlob(s){return sha1("blob "+bytesOf(s).length+"\0"+s);}
function validateSecond8Following(data,H){
 const {source,identity,declarations,project,suppliers,pool,standards,standardFull,macros,layouts}=data;
 const checks=[],check=(id,pass,detail=null)=>checks.push({id,pass:!!pass,detail});
 const compact=s=>s.replace(/\s+/g,"");
 function unwrap(s){s=compact(s);for(;;){if(!s.startsWith("(")||!s.endsWith(")"))return s;let p=0,whole=true;for(let i=0;i<s.length;i++){if(s[i]==="(")p++;if(s[i]===")")p--;if(p===0&&i!==s.length-1){whole=false;break;}}if(!whole)return s;s=s.slice(1,-1);}}
 function splitAnd(s){s=unwrap(s);let p=0,b=0;for(let i=0;i<s.length;i++){if(s[i]==="(")p++;if(s[i]===")")p--;if(s[i]==="[")b++;if(s[i]==="]")b--;if(s[i]==="∧"&&p===0&&b===0)return [s.slice(0,i),s.slice(i+1)];}return null;}
 function fields(s){const a=splitAnd(s);return a?[a[0],...fields(a[1])]:[unwrap(s)];}
 function proj(s,path){for(const n of path){const a=splitAnd(s);if(!a)throw Error("Missing conjunction in projection");s=a[n-1];}return unwrap(s);}
 function result(h){const i=h.lastIndexOf(" :\n");if(i<0)throw Error("Missing theorem result delimiter");return h.slice(i+3).replace(/\s*:=\s*$/,"");}
 const contract=name=>project.find(x=>x.name===name).contract;
 const decl=name=>declarations.theorems.find(x=>x.name===name);
 check("subject_sha",H.sha256(source)===identity.sha256);
 check("subject_git",H.gitBlob(source)===identity.git_blob);
 check("subject_bytes",H.bytesOf(source).length===identity.bytes);
 check("nine_bodies",(source.match(/^(?:private )?theorem /gm)||[]).length===9&&declarations.theorems.length===9);
 check("six_public",(source.match(/^theorem /gm)||[]).length===6);
 check("three_private_nat_helpers",(source.match(/^private theorem /gm)||[]).length===3);
 check("one_definition",(source.match(/^abbrev /gm)||[]).length===1&&declarations.definitions.length===1);
 check("six_audits",(source.match(/^#print axioms /gm)||[]).length===6);
 check("no_unchecked_commands",!/\b(sorry|admit|native_decide|unsafe)\b|^#eval /m.test(source));
 check("exact_direct_imports",JSON.stringify(source.match(/^import .+$/gm))===JSON.stringify([
  "import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightOpeningSources",
  "import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSixReverseZero",
  "import Lean.PrivateName"]));
 for(const r of suppliers){
  const s=pool[r.module].text;
  check("source_sha:"+r.module,H.sha256(s)===r.sha256);
  check("source_git:"+r.module,H.gitBlob(s)===r.git_blob);
  check("source_bytes:"+r.module,H.bytesOf(s).length===r.bytes);
 }
 for(const c of project){
  const s=pool[c.module].text;
  check("contract_hash:"+c.name,H.sha256(c.contract)===c.contract_sha256);
  check("complete_contract:"+c.name,s.includes(c.contract));
  check("contract_supplier:"+c.name,H.sha256(s)===c.source_sha256&&H.gitBlob(s)===c.source_git_blob);
 }
 for(const c of standards){
  const s=standardFull[c.module];
  check("standard_source:"+c.qualified_name,H.sha256(s)===c.source_sha256&&H.gitBlob(s)===c.source_git_blob);
  check("standard_text:"+c.qualified_name,H.sha256(c.text)===c.sha256&&s.includes(c.text));
 }
 for(const d of declarations.theorems){
  check("new_body:"+d.name,source.includes(d.body)&&H.sha256(d.body)===d.body_sha256);
  check("new_header:"+d.name,source.includes(d.header)&&H.sha256(d.header)===d.header_sha256);
  if(d.visibility==="public")check("no_word_context_omega:"+d.name,!/\bomega\b/.test(d.body));
 }
 for(const d of declarations.definitions)check("new_definition:"+d.name,source.includes(d.definition)&&H.sha256(d.definition)===d.sha256);
 check("four_pure_macros",macros.length===4);
 for(const m of macros){
  const owner=m.owner_module===identity.module?source:pool[m.owner_module].text;
  check("macro_owner:"+m.symbol,owner.includes(m.macro_text)&&H.sha256(owner)===m.owner_sha256);
  check("macro_target:"+m.symbol,m.macro_text.includes("`"+m.target_module)&&m.macro_text.includes("`"+m.target_declaration)&&pool[m.target_module].text.includes(m.target_contract.contract));
  check("macro_pure:"+m.symbol,/pure \(Lean\.mkIdent \(Lean\.mkPrivateNameCore/.test(m.macro_text)&&!/(elab|run_tac|eval|unsafe)/.test(m.macro_text));
 }
 const same=contract("SevenSevenSameJTrace").split(": List Nat),")[1];
 const even=contract("SevenEvenOpeningTrace").split(": List Nat),")[1];
 check("same_J_28_fields",fields(same).length===28&&layouts.same_J_field_names.length===28);
 check("even_33_fields",fields(even).length===33&&layouts.even_field_names.length===33);
 check("same_J_full_phase50_field",fields(same)[23]==="phase50SevenResidualX15=J++[16]");
 check("even_full_phase48_field",fields(even)[27]==="sevenPhase48Residual(y::D)14=(h::R)++[4]");
 check("eight_11_fields",fields(contract("SevenEightOpeningFacts").split(":=")[1]).length===11);
 check("eight_true_R_outlet",fields(contract("SevenEightOpeningFacts").split(":=")[1])[10]==="exitCarry(Q49).tail.tail.reverse0=1");
 check("raw_parent_retained",proj(result(decl("seven_eight_following_head_bounds").header),[1])===unwrap(result(contract("seven_eight_opening_five"))));
 check("generic_same_J_retained",proj(result(decl("seven_eight_following_head_ne_nine").header),[1])==="SevenSevenSameJTraceQ");
 const rawParent=result(contract("seven_eight_opening_five"));
 check("even_projection",proj(rawParent,[2,2,2,1])==="SevenEvenOpeningTraceQ");
 check("eight_projection",proj(rawParent,[2,2,2,2])==="SevenEightOpeningFactsQ");
 for(const [child,parent]of[
 ["returning_phase43_seven_eight_following_heads","returning_phase43_seven_eight_opening_five"],
 ["returning_phase12_two_second9_seven_eight_following_heads","returning_phase12_two_second9_seven_eight_opening_five"]]){
  const ph=contract(parent),ch=decl(child).header;
  check("whole_physical_parent:"+child,proj(result(ch),[1])===unwrap(result(ph)));
  check("unchanged_physical_hypotheses:"+child,compact(ch.slice(0,ch.lastIndexOf(" :\n")).replace(child,parent))===compact(ph.slice(0,ph.lastIndexOf(" :\n"))));
  check("earlier_physical_projection:"+child,proj(result(ph),[1,1,1,1,2])==="SevenSevenEarlierTraceQ");
  check("sameJ_physical_projection:"+child,proj(result(ph),[1,1,1,2])==="SevenSevenSameJTraceQ");
 }
 check("shared_b17_reuse",decl("phase50_eight_nine_following_impossible").body.includes("phase50_nine_following_impossible 17 B J (Or.inr rfl)"));
 check("same_R_actual_ports",decl("seven_eight_following_head_ne_nine").body.includes("hRne hJne hR9 hports.1 hXactual hmap50 hports.2.2.2"));
 check("phase48_full_terminal4",decl("phase48_three_following_head_bound").header.includes("sevenPhase48Residual (3::D) 14=(8::R)++[4]"));
 check("phase48_true_next_inlet0",decl("phase48_three_following_head_bound").body.includes("(D.headD 0)%10+(3+exitCarry D.reverse 0)%10"));
 check("actual_aligned_R_inlet00",decl("phase50_eight_nine_following_impossible").body.includes("aligned R 0 0=9::B"));
 check("actual_aligned_8_inlet00",decl("phase50_eight_nine_following_impossible").header.includes("X=aligned (8::R) 0 0"));
 check("no_large_context_cases",!/\b(interval_cases|omega)\b/.test(declarations.theorems.filter(x=>x.visibility==="public").map(x=>x.body).join("\n")));
 return {schema:"p196-seven-eight-following-author-validation/v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",count:checks.length,passed:checks.filter(x=>x.pass).length,failures:checks.filter(x=>!x.pass),checks,scope:"Exact source/interface/data checks only. No Lean, kernel, native arithmetic enumeration or accepted proof was executed."};
}
