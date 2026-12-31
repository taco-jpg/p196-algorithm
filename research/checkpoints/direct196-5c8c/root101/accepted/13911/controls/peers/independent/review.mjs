function utf8(s){const o=[];for(let i=0;i<s.length;i++){let c=s.charCodeAt(i);if(c>=0xd800&&c<=0xdbff){const d=s.charCodeAt(i+1);if(d>=0xdc00&&d<=0xdfff){c=0x10000+((c-0xd800)<<10)+(d-0xdc00);i++;}else c=0xfffd;}else if(c>=0xdc00&&c<=0xdfff)c=0xfffd;if(c<128)o.push(c);else if(c<2048)o.push(192|(c>>6),128|(c&63));else if(c<65536)o.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else o.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return o;}
function padded(a){const n=a.length,b=a.slice();b.push(128);while(b.length%64!==56)b.push(0);const hi=Math.floor(n/0x20000000),lo=(n*8)>>>0;for(let s=24;s>=0;s-=8)b.push((hi>>>s)&255);for(let s=24;s>=0;s-=8)b.push((lo>>>s)&255);return b;}
function hex(a){return a.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function rol(x,n){return (x<<n)|(x>>>(32-n));} function ror(x,n){return (x>>>n)|(x<<(32-n));}
function sha1(data){const b=padded(data);let h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];for(let p=0;p<b.length;p+=64){const w=[];for(let i=0;i<16;i++)w[i]=(b[p+4*i]<<24)|(b[p+4*i+1]<<16)|(b[p+4*i+2]<<8)|b[p+4*i+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,c,d,e,f]=h;for(let i=0;i<80;i++){let q,k;if(i<20){q=(c&d)|(~c&e);k=0x5a827999;}else if(i<40){q=c^d^e;k=0x6ed9eba1;}else if(i<60){q=(c&d)|(c&e)|(d&e);k=0x8f1bbcdc;}else{q=c^d^e;k=0xca62c1d6;}const t=(rol(a,5)+q+f+k+w[i])|0;f=e;e=d;d=rol(c,30);c=a;a=t;}h=h.map((v,i)=>(v+[a,c,d,e,f][i])|0);}return hex(h);}
function sha256(data){const k=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];const b=padded(data);let h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];for(let p=0;p<b.length;p+=64){const w=[];for(let i=0;i<16;i++)w[i]=(b[p+4*i]<<24)|(b[p+4*i+1]<<16)|(b[p+4*i+2]<<8)|b[p+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(ror(x,7)^ror(x,18)^(x>>>3))+w[i-7]+(ror(y,17)^ror(y,19)^(y>>>10)))|0;}let[a,c,d,e,f,g,j,l]=h;for(let i=0;i<64;i++){const t1=(l+(ror(f,6)^ror(f,11)^ror(f,25))+((f&g)^(~f&j))+k[i]+w[i])|0;const t2=((ror(a,2)^ror(a,13)^ror(a,22))+((a&c)^(a&d)^(c&d)))|0;l=j;j=g;g=f;f=(e+t1)|0;e=d;d=c;c=a;a=(t1+t2)|0;}h=h.map((v,i)=>(v+[a,c,d,e,f,g,j,l][i])|0);}return hex(h);}
function pin(s){const b=typeof s==="string"?utf8(s):s;return {bytes:b.length,sha256:sha256(b),blob:sha1(utf8("blob "+b.length+"\0").concat(b))};}





function review(F,pin,E) {
 const checks=[],check=(id,ok,details={})=>{checks.push({id,passed:!!ok,...details});return !!ok;};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const clean=s=>s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 const imports=s=>Array.from(clean(s).matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm),m=>m[1]);
 const blob=p=>p.git_blob||p.blob;
 const samePin=(a,b)=>a&&b&&a.bytes===b.bytes&&a.sha256===b.sha256&&blob(a)===blob(b);
 const block=(s,n)=>{const m=new RegExp("^(?:private )?(?:theorem|def) "+n+"(?=\\s)","m").exec(s);if(!m)return null;const tail=s.slice(m.index+m[0].length),next=/\n(?:private )?(?:theorem|def) /.exec(tail);return s.slice(m.index,next?m.index+m[0].length+next.index:s.length);};
 const header=(s,n)=>block(s,n)?.split(" := by")[0].split(" :=\n")[0];
 const s=F["source/BThirteenNineElevenReturn.lean"],a=F["audit/BThirteenNineElevenReturn.full1.audit.lean"],p=JSON.parse(F["dependency_plan.json"]),M=JSON.parse(F["author_path_map.json"]);
 for(const [path,q]of Object.entries(E))check("whole-input:"+path,typeof F[path]==="string"&&samePin(pin(F[path]),q),{pin:q});
 check("author-map-count",M.files.length===34&&M.payload_count===34&&M.payload_bytes===M.files.reduce((n,x)=>n+x.bytes,0));
 check("author-map-all-payload-pins",M.files.every(r=>samePin(pin(F[r.path]),r)));
 check("candidate-pins",samePin(pin(s),p.target.source)&&samePin(pin(a),p.target.audit));
 check("source-only-status",M.status==="SOURCE_ONLY_AUTHOR_CHECKS_PASS_INDEPENDENT_PEER_AND_NATIVE_PENDING"&&M.native_actions===0&&p.new_native_actions===0);
 check("authorship-disclosure",M.authorship.formal_source==="issue_frontier"&&M.authorship.mathematical_outline_and_width_boundaries==="Root"&&s.includes("Root supplied"));
 check("target-module",p.target.module==="P196.Direct196Overflow.BThirteenNineElevenReturn");
 check("exact-direct-imports",eq(imports(s),["Lean","P196.Direct196Overflow.BThirteenNineNineReturn","P196.Direct196Overflow.BSixFourteenFourteenReturn"]));
 check("audit-sole-import",eq(imports(a),[p.target.module]));
 check("explicit-options",["set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 1000000"].every(x=>s.includes(x)&&a.includes(x)));
 const cs=clean(s),ca=clean(a);
 check("no-proof-placeholders-or-execution",!/\b(sorry|admit|axiom|unsafe|native_decide|run_tac|run_cmd|eval|by_contra)\b/.test(cs.replace(/^#print axioms[^\n]*/gm,"")));
 check("exact-declaration-count",Array.from(cs.matchAll(/^theorem /gm)).length===1&&Array.from(cs.matchAll(/^def /gm)).length===1&&Array.from(cs.matchAll(/^private theorem /gm)).length===1&&Array.from(cs.matchAll(/^macro /gm)).length===5);
 const fullType=s.split("theorem previous_thirteen_nine_eleven\n")[1].split(" := by")[0].trim();
 const auditType=a.split("example\n")[1].split(" :=\n")[0].trim();
 const exactType="(t n : Nat) (d : Nat → Nat) (room : 4≤n)\n    (can : Canonical (orbit 196 t) d n)\n    (head : wordPrefix (columnSum d n) 3=[13,9,11]) :\n    ThirteenNineElevenEarlierAt t n d";
 check("full-public-type-exact",fullType===exactType&&auditType===exactType);
 check("audit-full-theorem-application",a.includes("previous_thirteen_nine_eleven t n d room can head"));
 const pred=s.split("def ThirteenNineElevenEarlierAt (t n : Nat) (d : Nat → Nat) : Prop :=\n")[1].split("\n/--")[0].trim();
 const inverse=a.split("ThirteenNineElevenEarlierAt t n d =\n  (")[1].split(") := rfl")[0].trim();
 check("literal-complete-predicate-inverse",pred===inverse,{characters:pred.length});
 check("predicate-anonymous-signature",ca.includes("#check (ThirteenNineElevenEarlierAt : Nat → Nat → (Nat → Nat) → Prop)"));
 check("audit-structure",Array.from(ca.matchAll(/^example\b/gm)).length===2&&Array.from(ca.matchAll(/^#check /gm)).length===1&&Array.from(ca.matchAll(/:= rfl/g)).length===1);
 const endpoints=["Direct196Overflow.BThirteenNineElevenReturn.previous_thirteen_nine_eleven","Direct196Overflow.BThirteenNineElevenReturn.ThirteenNineElevenEarlierAt"];
 check("source-and-audit-axiom-endpoints",eq(Array.from(cs.matchAll(/^#print axioms (\S+)$/gm),m=>m[1]),endpoints)&&eq(Array.from(ca.matchAll(/^#print axioms (\S+)$/gm),m=>m[1]),endpoints));
 check("no-extra-entry-premises",!/\bfourth\b|\bclock\b|\bage\b|\bmembership\b/.test(fullType)&&fullType===exactType);
 const aliases=[
 ["accepted13911NgCellLemma","BThirteenNineNineReturn","ng_cell"],
 ["accepted13911NineFork","BThirteenNineNineReturn","ng_0_1_9"],
 ["accepted13911InverseAt","BThirteenNineNineReturn","nongrowing_inverse_at"],
 ["accepted13911NextCut","BThirteenNineNineReturn","nongrowing_next_cut"],
 ["accepted13911FourthPorts","BSixFourteenFourteenReturn","fourth_ports"]];
 const aliasTypes={};
 for(const [macro,mod,n]of aliases){
   const ref=F["reference/"+(mod==="BThirteenNineNineReturn"?"1399":"61414")+"/source.lean"];
   const exact='macro "'+macro+'" : term =>\n  pure (mkIdent (mkPrivateNameCore\n    '+String.fromCharCode(96)+'P196.Direct196Overflow.'+mod+'\n    '+String.fromCharCode(96)+'Direct196Overflow.'+mod+'.'+n+'))';
   check("direct-private-alias:"+macro,s.includes(exact)&&ref.includes("private theorem "+n));
   aliasTypes[macro]=header(ref,n);
 }
 const official=F["reference/official/Lean.PrivateName.lean.txt"];
 check("official-private-name-definition",official.includes("def mkPrivateNameCore (mainModule : Name) (n : Name) : Name :=\n  Name.mkNum (privateHeader ++ mainModule) 0 ++ n"));
 check("official-private-name-header",official.includes("def privateHeader : Name := "+String.fromCharCode(96)+"_private"));
 const raw=block(s,"nongrowing_thirteen_nine_eleven_ports");
 check("raw-neutral-nine-both-arms",raw.includes("wordPrefix q 3=[6,9,15]")&&raw.includes("wordPrefix q 3=[6,14,15]")&&raw.includes("rcases accepted13911NineFork")&&raw.includes("Or.inl")&&raw.includes("Or.inr"));
 check("raw-neutral-nine-api-only",!raw.includes("actual_six_nine")&&raw.includes("accepted13911NgCellLemma q K 1 0 1 9")&&raw.includes("accepted13911NineFork (q 1) (carry q 2) (carry q (K-2)) cell1"));
 for(const [i,y,lo,hi]of [[0,13,0,0],[2,11,0,1],[2,11,1,1]])check("raw-non-nine-inverse:"+[i,y,lo,hi].join(","),raw.includes("accepted13911InverseAt q K "+[i,y,lo,hi].join(" ")+" ha"));
 const cells=[
  {name:"outer13",x:6,lo:0,hi:0,y:13,lowNext:0,farNext:1},
  {name:"nine-source9",x:9,lo:0,hi:1,y:9,lowNext:0,farNext:1},
  {name:"nine-source14",x:14,lo:0,hi:1,y:9,lowNext:1,farNext:1},
  {name:"third-after9",x:15,lo:0,hi:1,y:11,lowNext:1,farNext:1},
  {name:"third-after14",x:15,lo:1,hi:1,y:11,lowNext:1,farNext:0},
  {name:"retained-fourth9",x:9,lo:1,hi:0,y:9,lowNext:1,farNext:0}
 ];
 for(const x of cells)check("closed-cell:"+x.name,Math.floor((x.x+x.lo)/10)===x.lowNext&&Math.floor((x.x+x.farNext)/10)===x.hi&&(x.x+x.lo)%10+(x.x+x.farNext)%10===x.y,{cell:x});
 check("width4-reflection-code",s.includes("ad.2.2.2.1 1 (by omega)")&&s.includes("rw [show n-1-1=2 by omega,h1,h2] at reflected"));
 check("width5-center-code",s.includes("ad.2.2.2.2 2 (by omega) (by omega)")&&s.includes("rw [h2] at center"));
 check("width4-5-arithmetic",4-1-1===2&&9!==11&&5-1-2===2&&11%2===1);
 check("same-actual-predecessor-selected-once",Array.from(cs.matchAll(/actual_nongrowing_four_relation t n/g)).length===1&&s.includes("obtain ⟨r,R,canR,width,next,mapR,zero,noOverflow⟩"));
 check("mode-public-head13",s.includes("forward_head_gt_ten_nongrowing q K ha")&&s.includes("have first : nextColumns q K 0=13"));
 check("no-fourth-guard-head4",s.includes("actual_nongrowing_four_relation t n 13 9 11 (columnSum d n 3) d")&&s.includes("rw [prefix_four,h0,h1,h2]"));
 check("bound-applied-to-same-row",s.includes("BSixNineThirdBound.actual_six_nine_third_le_thirteen\n        (t-1) R r (by omega) canR pair")&&s.includes("change q 2≤13 at bound"));
 check("bound-only-after-raw-choice",s.indexOf("rcases choices with")>s.indexOf("nongrowing_thirteen_nine_eleven_ports q R")&&s.indexOf("actual_six_nine_third_le_thirteen\n")>s.indexOf("rcases choices with"));
 check("surviving-width6-midpoint-contradiction",s.includes("have index : R-3=3 := by omega")&&s.includes("rw [index,low3] at clash")&&s.includes("have roomR7 : 7≤R"));
 check("derived-clock-same-row",s.includes("actual_width_five_three (t-1) R r (by omega) canR")&&s.includes("have clock : 4≤t := by omega"));
 check("all-three-prefix-cuts",[[0,0,1,"low1","far1"],[1,1,1,"low2","far2"],[2,1,0,"low3","far3"]].every(x=>s.includes("accepted13911NextCut q R "+x.slice(0,3).join(" ")+" zero "+x.slice(3).join(" "))));
 check("fourth-ports-same-row",s.includes("accepted13911FourthPorts q R 1 adR (by omega) low3")&&s.includes("reverseRaw.trans far3"));
 check("actual-fourth-map",s.includes("folded_emission_no_overflow q R 3 (by omega) adR.2.2.2.1 zero")&&s.includes("rw [show R-1-3=R-4 by omega,low3,far4,mapR 3 (by omega)] at h"));
 check("physical-fourth-cut",s.includes("accepted13911NextCut q R 3 l c zero low4 far4")&&pred.includes("actualState R (columnSum r R) 4=⟨0,l,c,-1,true⟩"));
 check("complete-return-tuple",s.includes("exact ⟨can,head,room7,clock,r,R,l,c,canR,adR,width,roomR7,priorClock,\n    next,mapR,zero,noOverflow,source,low1,far1,low2,far2,low3,far3,\n    cut1,cut2,cut3,lbit,cbit,low4,far4,forward,reverse,emission,cut4⟩"));
 check("retained-fourth-nine-not-pruned",!/\bq 3[ ]*(?:≤|<|=)[ ]*8\b/.test(cs)&&!/\bcolumnSum r R 3[ ]*(?:≤|<|=)[ ]*8\b/.test(pred)&&pred.includes("SevenColumn.carry (columnSum r R 3) c=0"));
 const apiTypes={};
 for(const [path,names]of [
 ["reference/api/Actual196FourteenSourceEighteenZeroReturnStructure.lean",["forward_head_gt_ten_nongrowing","actual_nongrowing_four_relation"]],
 ["reference/api/Actual196FourteenSourceNineReturnSlice01.lean",["prefix_two","prefix_three","prefix_four","image_three"]],
 ["reference/api/Actual196FourteenSourceNineReturnSlice02.lean",["actual_width_five_three"]],
 ["reference/api/BSixNineThirdBound.lean",["actual_six_nine_third_le_thirteen"]]
 ])for(const n of names){apiTypes[n]=header(F[path],n);check("public-api-present:"+n,typeof apiTypes[n]==="string"&&!apiTypes[n].startsWith("private"));}
 check("correct-public-API-namespace",F["reference/api/Actual196FourteenSourceEighteenZeroReturnStructure.lean"].includes("namespace Actual196FourteenSourceEighteenZeroReturn")&&s.includes("open Actual196FourteenSourceEighteenZeroReturn\n"));
 check("age-api-own-width-five",apiTypes.actual_width_five_three.includes("(hL : 5 ≤ L)")&&apiTypes.actual_width_five_three.includes(": 3 ≤ t"));
 check("bound-api-own-width-five",apiTypes.actual_six_nine_third_le_thirteen.includes("(room : 5 ≤ n)")&&apiTypes.actual_six_nine_third_le_thirteen.includes("wordPrefix (columnSum d n) 2 = [6,9]"));
 const A=JSON.parse(F["reference/1399/providers.json"]),B=JSON.parse(F["reference/61414/providers.json"]);
 check("provider-counts",Object.keys(A.providers).length===122&&Object.keys(B.providers).length===97&&Object.keys(p.providers).length===124&&p.provider_count===124&&p.graph_count===125);
 check("literal122-base-records",Object.entries(A.providers).every(([m,r])=>eq(p.providers[m],r)));
 check("literal97-subset-records",Object.entries(B.providers).every(([m,r])=>eq(A.providers[m],r)&&eq(p.providers[m],r)));
 check("only-two-added-parents",eq(Object.keys(p.providers).filter(m=>!A.providers[m]).sort(),["P196.Direct196Overflow.BSixFourteenFourteenReturn","P196.Direct196Overflow.BThirteenNineNineReturn"]));
 check("runtime-and-limits-literal",eq(p.runtime,A.runtime)&&eq(p.runtime,B.runtime)&&eq(p.limits,A.limits)&&eq(p.limits,B.limits)&&eq(p.allowed_axioms,A.allowed_axioms)&&eq(p.allowed_axioms,B.allowed_axioms));
 check("runtime-expected",p.runtime.toolchain==="leanprover/lean4:v4.19.0"&&p.runtime.compiler_sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"&&p.runtime.checker_sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9");
 const actual={};
 for(const [m,r]of Object.entries(p.providers)){
   const t=F["provider_sources/"+m+".lean.txt"],is=imports(t); actual[m]=is;
   check("provider-source-graph:"+m,samePin(pin(t),r.source)&&eq(is,p.graph[m])&&eq(is,r.imports));
 }
 actual[p.target.module]=imports(s);
 const order=p.topological_order,pos=Object.fromEntries(order.map((m,i)=>[m,i]));
 check("topological-exact-node-set",order.length===125&&new Set(order).size===125&&eq([...order].sort(),Object.keys(actual).sort()));
 check("actual-import-topology",Object.entries(actual).every(([m,is])=>is.every(d=>!d.startsWith("P196.")||Object.hasOwn(pos,d)&&pos[d]<pos[m])));
 const seen=new Set();function visit(n){if(!n.startsWith("P196.")||seen.has(n))return;seen.add(n);for(const d of actual[n]||[])visit(d);}visit(p.target.module);
 check("minimal-reachable-closure",seen.size===125&&order.every(m=>seen.has(m)));
 check("standard-roots-only",eq(Array.from(new Set(Object.values(actual).flat().filter(x=>!x.startsWith("P196.")))).sort(),["Lean","Std"]));
 check("no-candidate-namespace-collision",Object.keys(p.providers).every(m=>!F["provider_sources/"+m+".lean.txt"].includes("namespace Direct196Overflow.BThirteenNineElevenReturn")));
 for(const [tag,mod]of [["1399","BThirteenNineNineReturn"],["61414","BSixFourteenFourteenReturn"]]){
   const m="P196.Direct196Overflow."+mod,r=p.providers[m],out=JSON.parse(F["reference/"+tag+"/outcome.json"]),reg=JSON.parse(F["reference/"+tag+"/accepted.json"]),done=JSON.parse(F["reference/"+tag+"/completion.json"]);
   check("parent:"+tag+":original-registry",eq(r.original_accepted_record,reg[m])&&Object.keys(reg).length===1);
   check("parent:"+tag+":whole-evidence-pins",["outcome","accepted","completion","source","audit","providers"].every(k=>samePin(pin(F["reference/"+tag+"/"+k+(["source","audit"].includes(k)?".lean":".json")]),p.exact_parent_references[tag][k])));
   check("parent:"+tag+":accepted-source-object-audit",out.status==="SCOPED_RESEARCH_ACCEPTANCE"&&out.module===m&&samePin(out.source,r.source)&&samePin(out.audit,r.audit)&&samePin(out.object,r.object)&&samePin(reg[m].source,out.source)&&samePin(reg[m].audit,out.audit)&&samePin(reg[m].object,out.object));
   check("parent:"+tag+":four-named-original-actions",eq(out.actions.map(x=>x.name),["strict-build","official-same-object-replay","imported-axiom-audit","full-type-audit"]));
   for(const action of out.actions)check("parent:"+tag+":action:"+action.name,action.status==="passed"&&action.exit_code===0&&action.wall_timeout===false&&action.wall_limit_seconds===1200&&action.cpu_limit_seconds===1200&&action.address_space_limit_bytes===8589934592&&action.LEAN_NUM_THREADS==="1");
   check("parent:"+tag+":original-actions-summary",eq(r.evidence.original_actions,out.actions.map(x=>({name:x.name,status:x.status,exit_code:x.exit_code,log_sha256:x.log_sha256}))));
   check("parent:"+tag+":completion-join",done.status==="SCOPED_RESEARCH_ACCEPTANCE"&&done.successful_proof_actions===4&&eq(done.targets,[m])&&samePin(done.accepted_registry,pin(F["reference/"+tag+"/accepted.json"])));
   check("parent:"+tag+":allowed-axioms-only",Object.values(out.axioms).every(xs=>xs.every(x=>["propext","Classical.choice","Quot.sound"].includes(x))));
 }
 const failures=checks.filter(x=>!x.passed);
 return {schema:"p196.thirteen-nine-eleven.independent-static-review.v1",status:failures.length?"FINDINGS":"PASS_SOURCE_API_SCOPE",reviewer:"/root/lean_environment/retained169_scope_check",source_author:"/root/issue_frontier",mathematical_contributor:"/root",summary:{executed_static_checks:checks.length,static_failures:failures.length,whole_input_bodies:Object.keys(E).length,provider_source_bodies:124,actual_p196_import_edges:Object.values(actual).flat().filter(x=>x.startsWith("P196.")).length,all_import_edges:Object.values(actual).flat().length},checks,failures,full_public_type:fullType,predicate_body:pred,aliasTypes,apiTypes,closed_cells:cells,scope:{module:p.target.module,full_theorems:1,predicate_signatures:1,predicate_bodies:1,axiom_endpoints:2,providers:124,p196_nodes:125,standard_roots:["Lean","Std"]},actions:{native_calls:0,accepted_proof_replays:0,provider_rebuilds:0,provider_object_reads:0,transition_searches:0,closed_local_cells_checked:cells.length,host_calls:0,candidate_mutations:0},limits:["Static/source/API peer only; no Lean elaboration or candidate acceptance is claimed.","Donor receipts are original reused records; their action log bodies and binary objects are not reread by this source peer.","Existing provider source bodies are inspected for exact identity and direct imports; their accepted proofs are not re-reviewed."]};
}
