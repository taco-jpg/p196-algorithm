function utf8(s){const o=[];for(let i=0;i<s.length;i++){let c=s.charCodeAt(i);if(c>=0xd800&&c<=0xdbff){const d=s.charCodeAt(i+1);if(d>=0xdc00&&d<=0xdfff){c=0x10000+((c-0xd800)<<10)+(d-0xdc00);i++;}else c=0xfffd;}else if(c>=0xdc00&&c<=0xdfff)c=0xfffd;if(c<128)o.push(c);else if(c<2048)o.push(192|(c>>6),128|(c&63));else if(c<65536)o.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else o.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return o;}
function padded(a){const n=a.length,b=a.slice();b.push(128);while(b.length%64!==56)b.push(0);const hi=Math.floor(n/0x20000000),lo=(n*8)>>>0;for(let s=24;s>=0;s-=8)b.push((hi>>>s)&255);for(let s=24;s>=0;s-=8)b.push((lo>>>s)&255);return b;}
function hex(a){return a.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function rol(x,n){return (x<<n)|(x>>>(32-n));} function ror(x,n){return (x>>>n)|(x<<(32-n));}
function sha1(data){const b=padded(data);let h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];for(let p=0;p<b.length;p+=64){const w=[];for(let i=0;i<16;i++)w[i]=(b[p+4*i]<<24)|(b[p+4*i+1]<<16)|(b[p+4*i+2]<<8)|b[p+4*i+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,c,d,e,f]=h;for(let i=0;i<80;i++){let q,k;if(i<20){q=(c&d)|(~c&e);k=0x5a827999;}else if(i<40){q=c^d^e;k=0x6ed9eba1;}else if(i<60){q=(c&d)|(c&e)|(d&e);k=0x8f1bbcdc;}else{q=c^d^e;k=0xca62c1d6;}const t=(rol(a,5)+q+f+k+w[i])|0;f=e;e=d;d=rol(c,30);c=a;a=t;}h=h.map((v,i)=>(v+[a,c,d,e,f][i])|0);}return hex(h);}
function sha256(data){const k=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];const b=padded(data);let h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];for(let p=0;p<b.length;p+=64){const w=[];for(let i=0;i<16;i++)w[i]=(b[p+4*i]<<24)|(b[p+4*i+1]<<16)|(b[p+4*i+2]<<8)|b[p+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(ror(x,7)^ror(x,18)^(x>>>3))+w[i-7]+(ror(y,17)^ror(y,19)^(y>>>10)))|0;}let[a,c,d,e,f,g,j,l]=h;for(let i=0;i<64;i++){const t1=(l+(ror(f,6)^ror(f,11)^ror(f,25))+((f&g)^(~f&j))+k[i]+w[i])|0;const t2=((ror(a,2)^ror(a,13)^ror(a,22))+((a&c)^(a&d)^(c&d)))|0;l=j;j=g;g=f;f=(e+t1)|0;e=d;d=c;c=a;a=(t1+t2)|0;}h=h.map((v,i)=>(v+[a,c,d,e,f,g,j,l][i])|0);}return hex(h);}
function pin(s){const b=typeof s==="string"?utf8(s):s;return {bytes:b.length,sha256:sha256(b),blob:sha1(utf8("blob "+b.length+"\0").concat(b))};}





function review10459(I) {
 const checks=[];const need=(ok,name)=>checks.push({name,passed:!!ok});
 const exact=(s,p)=>{const q=pin(s);return q.bytes===p.bytes&&q.sha256===p.sha256&&q.blob===(p.git_blob||p.blob);};
 const compact=s=>s.replace(/\s+/g,""),one=(s,x)=>s.split(x).length-1;
 const F=I.files,M=JSON.parse(I.author_map),P=JSON.parse(F["dependency_plan.json"]),O=JSON.parse(F["reference/original138_plan.json"]);
 const S=F["BTenFourFiveNineReturn.lean"],A=F["BTenFourFiveNineReturn.full1.audit.lean"];
 need(pin(I.author_map).blob==="bbc8e52cf521c8a5f5739c7d5b797090433ccf2c","exact frozen author map");
 need(M.files.length===31&&Object.keys(F).length===31,"complete31 payloads");
 for(const r of M.files)need(exact(F[r.relative_path],r),"whole packet identity: "+r.relative_path);
 need(exact(S,M.selected_source)&&pin(S).blob==="1137e169ea85e3593467e3e7055824d02002fc19","selected source");
 need(exact(A,M.selected_audit)&&pin(A).blob==="400fabb9dd3c421d6a029996661a0856d6d91471","selected audit");
 need(exact(F["dependency_plan.json"],M.dependency_plan)&&pin(F["dependency_plan.json"]).blob==="f437c156c828f821c426b603497e6a1aad558d9f","selected plan");
 need(JSON.stringify(P.providers)===JSON.stringify(O.providers),"all138 original provider records literal");
 need(Object.keys(P.providers).length===138&&Object.keys(I.provider_sources).length===138,"138 exact accepted-source texts");
 const imports=s=>s.split("\n").filter(l=>/^import\s/.test(l)).flatMap(l=>l.replace(/^import\s+/,"").trim().split(/\s+/));
 for(const[m,r]of Object.entries(P.providers)){
  need(exact(I.provider_sources[m],r.source),"accepted source identity: "+m);
  need(JSON.stringify(imports(I.provider_sources[m]))===JSON.stringify(r.imports),"actual imports: "+m);
  need(JSON.stringify(P.graph[m])===JSON.stringify(r.imports),"graph import row: "+m);
  need(r.object!==null&&typeof r.object==="object","inherited object pin present: "+m);
 }
 const pending=Object.entries(P.pending_providers),pd=pending[0][1];
 need(pending.length===1&&pending[0][0]==="P196.Direct196Overflow.BNineFourteenZeroExclusion","sole pending9140 supplier");
 need(pd.status==="SOURCE_ONLY_UNCOMPILED"&&!pd.object&&exact(F["reference/BNineFourteenZeroExclusion.lean"],pd.source),"pending source bound without acceptance");
 need(JSON.stringify(imports(F["reference/BNineFourteenZeroExclusion.lean"]))===JSON.stringify(pd.imports),"pending actual imports");
 need(JSON.stringify(imports(S))===JSON.stringify(P.target.imports),"target actual imports");
 need(P.target.status==="SOURCE_ONLY_UNCOMPILED"&&P.native_actions===0&&P.accepted_proof_replays===0,"target remains source-only");
 need(P.accepted_provider_count===138&&P.pending_provider_count===1&&P.node_count===140,"exact138accepted/1pending/140nodes");
 const G=P.graph,T=P.topological_order,seen=new Set(),roots=new Set();
 function visit(m){if(seen.has(m))return;if(!G[m]){roots.add(m);return;}seen.add(m);for(const d of G[m])visit(d);}
 visit(P.target.module);
 need(Object.keys(G).length===140&&T.length===140&&new Set(T).size===140,"distinct140-node order");
 need(seen.size===140&&Object.keys(G).every(m=>seen.has(m)),"minimal transitive closure");
 need(JSON.stringify([...roots].sort())===JSON.stringify(["Lean","Std"]),"only Lean/Std roots");
 need(Object.values(G).reduce((n,x)=>n+x.length,0)===216&&Object.values(G).flat().filter(x=>x.startsWith("P196.")).length===211,"216 edges/211P196 edges");
 for(const[m,ds]of Object.entries(G))need(ds.every(d=>!G[d]||T.indexOf(d)<T.indexOf(m)),"topological order: "+m);
 const pub=JSON.parse(F["public_contract.json"]),pred=JSON.parse(F["predicate_contract.json"]);
 const start=S.indexOf("theorem "+pub.name);
 need(S.slice(start,S.indexOf(" := by",start))===pub.header,"complete public theorem header");
 need(pub.raw_type===P.target.theorem_endpoints[0].raw_type,"full type matches frozen plan");
 need(pub.header.includes("(can : Canonical (orbit 196 t) d n)")&&pub.header.includes("(head : wordPrefix (columnSum d n) 4=[10,4,5,9])")&&!/\b(room|width|clock|mode|bit|carry)\b/.test(pub.raw_type),"only actual canonical/head4 entry assumptions");
 need([...S.matchAll(/^theorem\s+(\w+)/gm)].map(x=>x[1]).join(",")===pub.name,"one public theorem");
 need([...S.matchAll(/^def\s+(\w+)/gm)].map(x=>x[1]).join(",")===pred.name,"one public predicate");
 const ds=S.indexOf("def "+pred.name),de=S.indexOf(":=",ds),end=S.indexOf("\ntheorem ",de);
 need(S.slice(ds,de).includes(pred.signature)&&compact(S.slice(de+2,end))===compact(pred.body),"whole source predicate body");
 need(pred.signature===P.target.definition_endpoints[0].signature&&pred.body===P.target.definition_endpoints[0].body,"whole predicate matches frozen plan");
 need(compact(A.slice(A.indexOf("example\n")+"example".length,A.indexOf(" :=\n")))===compact(pub.raw_type),"full theorem audit type");
 need(A.includes("_root_.Direct196Overflow.BTenFourFiveNineReturn.previous_ten_four_five_nine t n d can head"),"exact endpoint audit application");
 need(A.includes("example : Nat → Nat → (Nat → Nat) → Prop :="),"complete predicate signature audit");
 const ab=A.indexOf(" =\n    (")+8,ae=A.lastIndexOf(") := rfl");
 need(ab>=8&&ae>ab&&compact(A.slice(ab,ae))===compact(pred.body),"complete expanded predicate body audit");
 need((A.match(/^example\b/gm)||[]).length===3,"full1/predicate signature/body audit counts");
 const prints=["Direct196Overflow.BTenFourFiveNineReturn.previous_ten_four_five_nine","Direct196Overflow.BTenFourFiveNineReturn.TenFourFiveNineEarlierAt"];
 for(const[n,s]of [["source",S],["audit",A]])need(JSON.stringify([...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]))===JSON.stringify(prints),n+" two exact axiom endpoints");
 const att=JSON.parse(F["utility_attribution.json"]);
 need(att.donors.length===15&&att.private_alias_count===8&&att.public_declared_donor_count===7&&att.accepted_helper_copies===0,"eight private/seven public suppliers; zero copied proofs");
 for(const d of att.donors){
  need(exact(F[d.reference_path],d.source)&&F[d.reference_path]===I.provider_sources[d.module],"whole supplier source: "+d.name);
  need(F[d.reference_path].includes(d.declaration_body)&&pin(d.declaration_body).bytes===d.declaration_bytes&&pin(d.declaration_body).sha256===d.declaration_sha256,"exact supplied declaration: "+d.name);
  need(d.new_proof_credit===0&&d.accepted_body_copied_into_target===false&&!S.includes(d.declaration_body),"no copied proof credit: "+d.name);
  if(d.kind==="private_direct_alias")need(S.includes(d.macro+"["+d.name+"]"),"exact direct alias call: "+d.name);
 }
 need(S.includes("Lean.mkPrivateNameCore supplier (space ++ n.getId)")&&S.includes("`P196.Direct196Overflow.BTenEighteenZeroNineReturn")&&S.includes("`P196.Actual196BandP1EscapeRestriction"),"official private-name construction uses defining modules");
 need(S.includes("open _root_.Actual196FourteenSourceNineReturnSlice")&&S.includes("open _root_.Actual196FourteenSourceEighteenZeroReturn")&&!S.includes("open B"),"qualified selective supplier namespaces");
 need(one(S,"ZeroGapASecondActual.previous_columns")===1,"one actual predecessor selection");
 need(S.includes("previous_columns t n d (by omega) can")&&S.includes("actual_width_five_three (t-1) R r (by omega) canR"),"same predecessor canonical and age");
 need(S.includes("n=5 ∨ n=6 ∨ n=7")&&S.includes("n-1-1=3")&&S.includes("n-1-2=3")&&S.includes("adCurrent.2.2.2.2 3"),"all width5/6/7 exclusions present");
 need(S.includes("nextWidth q R≤R+1")&&S.includes("image_four q R n d (by omega) maps"),"same-row width transfer and four-column map");
 need(pred.body.includes("∀ i, i<n → nextColumns (columnSum r R) R i=columnSum d n i"),"full all-index map retained");
 need(pred.body.includes("8≤n")&&pred.body.includes("4≤t")&&pred.body.includes("7≤R")&&pred.body.includes("3≤t-1"),"derived current/source widths and clocks");
 need(pred.body.includes("R=n ∧ carry (columnSum r R) R=0")&&pred.body.includes("R+1=n ∧ carry (columnSum r R) R=1"),"both exact width modes");
 need(pred.body.includes("NoOverflow [10,4,5,9] (wordPrefix (columnSum r R) 4) 0 0")&&pred.body.includes("OverflowTail [4,5,9] (segment (columnSum r R) 1 3) 9 0 1"),"complete relation/tail fields");
 need(pred.body.includes("[5,2,2,9+5*z]")&&pred.body.includes("∃ z, z<2"),"both NG neutral-nine arms");
 need(S.includes("actual_nine_fourteen_zero_impossible\n        t R r can bad")&&one(S,"actual_nine_fourteen_zero_impossible")===1,"pending9140 applies only to same actual zero-third source");
 need(pred.body.includes("[9,14,9,18]")&&pred.body.includes("∃ f, f<2"),"both final G reflected bits retained");
 const nc=["⟨0,0,0,-1,true⟩","⟨0,0,0,-1,true⟩","⟨0,0,1,-1,true⟩","⟨0,z,1,-1,true⟩"],gc=["⟨1,0,1,0,true⟩","⟨1,1,1,5,true⟩","⟨1,1,1,0,true⟩","⟨1,1,f,Int.ofNat (8+f),true⟩"];
 for(let i=0;i<4;i++){need(pred.body.includes("actualState R (columnSum r R) "+(i+1)+"="+nc[i]),"NG physical cut"+(i+1));need(pred.body.includes("actualState R (columnSum r R) "+(i+1)+"="+gc[i]),"G physical cut"+(i+1));}
 need(S.includes("show R-1-1=R-2 by omega")&&S.includes("show R-1-2=R-3 by omega")&&S.includes("show R-1-3=R-4 by omega"),"explicit reflected natural subtraction");
 const norm=JSON.parse(F["history/local_binder_normalization.json"]);let draft=F["history/original_draft.lean"];
 for(const[a,b]of norm.edits){need(one(draft,a)===1,"unique original lexical edit "+a);draft=draft.replace(a,b);}
 need(draft===F["history/width7_draft.lean"],"exact pre-native lexical successor");
 need(norm.native_failure_claimed===false&&JSON.parse(F["history/width8_strengthening.json"]).native_failure_claimed===false,"no invented native failure in author history");
 const scalar=[],y=[10,4,5,9];
 function search(mode,i,lo,hi,q,lows,fars){if(i===4){scalar.push({mode,q,lows,fars});return;}for(let x=0;x<19;x++)for(let h=0;h<2;h++){if(Math.floor((x+h)/10)!==hi)continue;const out=mode===0?(x+lo)%10+(x+h)%10:i===0?1+(x+lo)%10:(x+lo)%10+(q[i-1]+hi)%10;if(out!==y[i])continue;search(mode,i+1,Math.floor((x+lo)/10),h,[...q,x],[...lows,Math.floor((x+lo)/10)],[...fars,h]);}}
 search(0,0,0,0,[],[],[]);search(1,0,0,1,[],[],[]);
 need(scalar.length===7&&scalar.filter(x=>x.mode===0).length===2,"independent seven local scalar assignments");
 const retained=scalar.filter(x=>x.mode===0||x.q[2]!==0);
 need(scalar.filter(x=>x.mode===1&&x.q[2]===0).length===3&&retained.length===4,"only three growing zero-third rows excluded via pending9140");
 const expected=[{mode:0,q:[5,2,2,9],lows:[0,0,0,0],fars:[0,0,1,1]},{mode:0,q:[5,2,2,14],lows:[0,0,0,1],fars:[0,0,1,1]},{mode:1,q:[9,14,9,18],lows:[0,1,1,1],fars:[1,1,1,0]},{mode:1,q:[9,14,9,18],lows:[0,1,1,1],fars:[1,1,1,1]}];
 need(JSON.stringify(retained)===JSON.stringify(expected),"four retained coefficient/port assignments exact");
 for(const r of retained)if(r.mode===1)need(JSON.stringify(r.q.map((x,i)=>(x+r.fars[i])%10))===JSON.stringify([0,5,0,8+r.fars[3]]),"G physical delay at far4="+r.fars[3]);
 need(I.reuse_9140_review.map==="ff5b4f0590ee548ad09cdeb64e7fe59fb2616c60"&&I.reuse_9140_review.status==="SOURCE_REVIEW_COMPLETE_NATIVE_PENDING","existing9140 peer reused without acceptance inference");
 return{schema:"p196.10459.independent-review.actual-checks.v1",passed:checks.filter(x=>x.passed).length,failed:checks.filter(x=>!x.passed).length,checks,scalar_cases:scalar,qualification:"Actual JS source/identity/import/API/audit and finite-local arithmetic checks; not Lean acceptance or actual orbit occurrence.",native_actions:0,provider_rebuilds:0,provider_replays:0,object_reads:0,source_edits:0};
}
