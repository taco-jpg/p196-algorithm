function utf8(s){const o=[];for(let i=0;i<s.length;i++){let c=s.charCodeAt(i);if(c>=0xd800&&c<=0xdbff){const d=s.charCodeAt(i+1);if(d>=0xdc00&&d<=0xdfff){c=0x10000+((c-0xd800)<<10)+(d-0xdc00);i++;}else c=0xfffd;}else if(c>=0xdc00&&c<=0xdfff)c=0xfffd;if(c<128)o.push(c);else if(c<2048)o.push(192|(c>>6),128|(c&63));else if(c<65536)o.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else o.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return o;}
function padded(a){const n=a.length,b=a.slice();b.push(128);while(b.length%64!==56)b.push(0);const hi=Math.floor(n/0x20000000),lo=(n*8)>>>0;for(let s=24;s>=0;s-=8)b.push((hi>>>s)&255);for(let s=24;s>=0;s-=8)b.push((lo>>>s)&255);return b;}
function hex(a){return a.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function rol(x,n){return (x<<n)|(x>>>(32-n));} function ror(x,n){return (x>>>n)|(x<<(32-n));}
function sha1(data){const b=padded(data);let h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];for(let p=0;p<b.length;p+=64){const w=[];for(let i=0;i<16;i++)w[i]=(b[p+4*i]<<24)|(b[p+4*i+1]<<16)|(b[p+4*i+2]<<8)|b[p+4*i+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,c,d,e,f]=h;for(let i=0;i<80;i++){let q,k;if(i<20){q=(c&d)|(~c&e);k=0x5a827999;}else if(i<40){q=c^d^e;k=0x6ed9eba1;}else if(i<60){q=(c&d)|(c&e)|(d&e);k=0x8f1bbcdc;}else{q=c^d^e;k=0xca62c1d6;}const t=(rol(a,5)+q+f+k+w[i])|0;f=e;e=d;d=rol(c,30);c=a;a=t;}h=h.map((v,i)=>(v+[a,c,d,e,f][i])|0);}return hex(h);}
function sha256(data){const k=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];const b=padded(data);let h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];for(let p=0;p<b.length;p+=64){const w=[];for(let i=0;i<16;i++)w[i]=(b[p+4*i]<<24)|(b[p+4*i+1]<<16)|(b[p+4*i+2]<<8)|b[p+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(ror(x,7)^ror(x,18)^(x>>>3))+w[i-7]+(ror(y,17)^ror(y,19)^(y>>>10)))|0;}let[a,c,d,e,f,g,j,l]=h;for(let i=0;i<64;i++){const t1=(l+(ror(f,6)^ror(f,11)^ror(f,25))+((f&g)^(~f&j))+k[i]+w[i])|0;const t2=((ror(a,2)^ror(a,13)^ror(a,22))+((a&c)^(a&d)^(c&d)))|0;l=j;j=g;g=f;f=(e+t1)|0;e=d;d=c;c=a;a=(t1+t2)|0;}h=h.map((v,i)=>(v+[a,c,d,e,f,g,j,l][i])|0);}return hex(h);}
function pin(s){const b=typeof s==="string"?utf8(s):s;return {bytes:b.length,sha256:sha256(b),blob:sha1(utf8("blob "+b.length+"\0").concat(b))};}




function review(F,pin){
 const E={"source":{"bytes":5023,"sha256":"3e6011dfe8ba4186c713d37c33713cc586e83fec998b62fb5f1fff62e7e8ae01","blob":"3a108d430ab1f49057092f4ac40caeaed02e208e"},"audit":{"bytes":892,"sha256":"ed9644e2a84e31dba1581e4e20389dbbab95800db311a8091b641aa80cde2ca1","blob":"71dacdb54f8cfb480a9dc843dfc66fdd9ed93802"},"plan":{"bytes":169448,"sha256":"05ba679fa39dec594fadf551362cfb0576d6c370a6d4701683612be2dc5bc6f5","blob":"24a133b9ed3262ebd37735dcb1257989b1db29f6"},"author":{"bytes":1145,"sha256":"3c695076596723322c7338e27deb3f35e492c7481963a6e680abbe625a57c146","blob":"f972126559800fc826ac7b5f227ff01b58c0fbf9"},"publication":{"bytes":1116,"sha256":"9be8bcd41dce85dedad0276f8b41dd901d69c63e19a7bc6ac7773ddc8ae1837f","blob":"3ad4cc47c44871263dda70bffd2b910b574daf19"},"paired_plan":{"bytes":246329,"sha256":"2e0dfac9159a955f28e441cf337675c8e2ce466e65dbd7e4730c4fe236301993","blob":"ad69759831b2026dec3defd46e19caeaa7d2699d"},"balances":{"bytes":11639,"sha256":"4005e97689bdbbd0cc2092ab20eda793f6c0a9fd432bc516b595fa2cdb238347","blob":"8b572c6c8f300304ce7179f56f2ec85de34e916b"},"obstruction":{"bytes":6182,"sha256":"5af75db591ff6c08a86fc9bbdaa78893ec9ae548c67402bd90ccf1d179e598a9","blob":"3ddb8b621c135b0653d57096e55ab16dcef123e3"},"uniqueness":{"bytes":7614,"sha256":"6617b12891fa3c32c9881497d0fc64f34423eb49e2d810d157da3f54f1719fe9","blob":"712f5034370d4aa45ecdaa613e20390ced9992e4"},"actual_relation":{"bytes":12831,"sha256":"adcf077d27171700115971c97e7fa6a23a0afcaf8a351893952d00a18a8df147","blob":"618e22904cdfe5b1c7b977622368ec87ecc10c6d"},"transducer":{"bytes":10333,"sha256":"0a93622752fa22cf6c8de2efc8500dc313498d59831bb0e5381b3b351e0ab03e","blob":"c9ba79545ec486297946c418014190f1e6f3a1f0"},"cp162_binding":{"bytes":14891,"sha256":"0b09485ab828c10dba6f460b3081252cbb3896cbdc448d9f4b27d43ab424ed48","blob":"2e67b59f34766ae5b7562bdb064932f5cfd992d0"},"balances_original_result":{"bytes":7906,"sha256":"6c4ed8e02dd6f6080490d65c58803657501eca92739f3697f913fc6ff6d4c3d3","blob":"46bfb8517df57cd2996076f567fae44fccb6e7a7"},"obstruction_original_result":{"bytes":7364,"sha256":"a259ce2b6799caa2f6d94de7d737ca404c0adb4f4f9ec2325d3e2be46a29bde7","blob":"21acafdaa34076074bf8f52fade48d98a19f022b"},"restoration_publication":{"bytes":10324,"sha256":"12ff69a03dc4f81d03da4348a090f1b52b34469ecf547f1c3359c59d3b6659fd","blob":"c9e60662df49ec70766f1cf9ca3b0cfe8b199de5"}};
 const checks=[];
 const need=(name,pass,detail)=>checks.push({name,passed:!!pass,...(detail===undefined?{}:{detail})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const id=x=>({bytes:x.bytes,sha256:x.sha256,blob:x.git_blob??x.blob});
 const same=(a,b)=>eq(id(a),id(b));
 const compact=s=>s.replace(/\s+/g,"");
 const count=(s,x)=>s.split(x).length-1;
 const clean=s=>s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 const imports=s=>[...s.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]);
 const prints=s=>[...s.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]);
 function decl(s,name){const re=new RegExp("^(?:private )?(?:theorem|def|lemma) "+name+"(?=\\s)","m"),m=re.exec(s);if(!m)return "";const a=s.indexOf(":=",m.index);return a<0?"":s.slice(m.index,a);}
 for(const[k,e]of Object.entries(E))need("whole original input "+k,same(pin(F[k]),e));
 const s=F.source,a=F.audit,P=JSON.parse(F.plan),Q=JSON.parse(F.paired_plan),B=JSON.parse(F.cp162_binding),RP=JSON.parse(F.restoration_publication);
 const ns="Direct196Overflow.BTwoTwoSixTwoObstruction",target="P196."+ns;
 const endpoints=["actual_two_two_six_two_impossible","actual_four_four_twelve_four_impossible"],prefixes=["[2,2,6,2]","[4,4,12,4]"];
 need("exact namespace",s.includes("namespace "+ns+"\n")&&s.endsWith("end "+ns+"\n"));
 need("one original direct import",eq(imports(s),P.target.imports)&&eq(imports(s),["P196.Actual196TwoFourteenOuterOneZeroFiveFamilySixteenEighteenNineObstruction"]));
 need("audit imports only selected module",eq(imports(a),[target]));
 need("exact public declaration names",eq([...s.matchAll(/^theorem (\S+)/gm)].map(x=>x[1]),endpoints));
 need("four exact private declaration names",eq([...s.matchAll(/^private theorem (\S+)/gm)].map(x=>x[1]),["two_two_six_two_reference","four_four_twelve_four_reference","two_two_six_two_nongrowing_source","four_four_twelve_four_nongrowing_source"]));
 need("no new definitions or axioms",!/^\s*(?:private )?(?:def|abbrev|axiom|opaque|instance)\b/m.test(clean(s)));
 need("no proof escape, query, or private alias",!/(?:\bsorry\b|\badmit\b|\bunsafe\b|\bnative_decide\b|#eval|#reduce|#run|elab_rules|run_tac|mkPrivateNameCore|_private\.|^macro )/m.test(clean(s)));
 need("exact elaboration options",eq([...s.matchAll(/^set_option .+$/gm)].map(x=>x[0]),["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 20000","set_option maxHeartbeats 1000000"]));
 for(let i=0;i<2;i++){
  const expected="theorem "+endpoints[i]+" (t L : Nat) (d : Nat → Nat) (room : 5≤L) (can : Canonical (orbit 196 t) d L) (head : wordPrefix (columnSum d L) 4="+prefixes[i]+") : False ";
  need("complete public type "+endpoints[i],compact(decl(s,endpoints[i]))===compact(expected));
  const audited="#check (_root_."+ns+"."+endpoints[i]+" : (t L : Nat) → (d : Nat → Nat) → 5≤L → Canonical (orbit 196 t) d L → wordPrefix (columnSum d L) 4="+prefixes[i]+" → False)";
  need("complete audited type "+endpoints[i],compact(a).includes(compact(audited)));
 }
 need("two literal source axiom endpoints",eq(prints(s),endpoints));
 need("two literal audit axiom endpoints",eq(prints(a),endpoints.map(x=>ns+"."+x)));
 need("full2 and no predicates",count(a,"#check (")===2&&!/\brfl\b|#eval|\bexample\b/.test(a)&&P.target.full_theorem_assertions===2&&P.target.definition_signatures===0&&P.target.definition_body_assertions===0&&P.target.axiom_endpoint_count===2&&eq(P.target.definition_endpoints,[]));
 need("source and audit identities in plan",same(P.target.source,pin(s))&&same(P.target.audit,pin(a)));
 need("plan target and endpoint names exact",P.target.module===target&&eq(P.target.theorem_endpoints,endpoints.map(x=>ns+"."+x)));
 need("earlier paired plan full identity",same(P.reference_pair_plan,pin(F.paired_plan)));
 need("exact108 provider count and109 node count",P.provider_count===108&&P.p196_node_count===109&&Object.keys(P.providers).length===108&&P.full_graph_order.length===109&&!P.providers[target]);
 const actual={};
 for(const[m,row]of Object.entries(P.providers)){
  const src=F.provider_sources[m];actual[m]=imports(src);
  need("literal provider, exact source, actual imports "+m,eq(row,Q.providers[m])&&same(pin(src),row.source)&&eq(actual[m],row.imports));
 }
 const seen=new Set(),active=new Set(),missing=[],cycles=[],standard=new Set();
 function visit(m){if(!m.startsWith("P196.")){standard.add(m);return;}if(active.has(m)){cycles.push(m);return;}if(seen.has(m))return;if(!actual[m]){missing.push(m);return;}active.add(m);actual[m].forEach(visit);active.delete(m);seen.add(m);}
 imports(s).forEach(visit);
 need("minimal108 closure from actual source imports",seen.size===108&&Object.keys(P.providers).every(x=>seen.has(x))&&missing.length===0&&cycles.length===0);
 need("actual and recorded standard root is Std",eq([...standard].sort(),["Std"])&&eq(P.standard_roots,["Std"]));
 const order=new Map(P.topological_order.map((x,i)=>[x,i])),bad=[];
 for(const[m,ds]of Object.entries(actual))for(const d of ds)if(d.startsWith("P196.")&&!(order.has(d)&&order.get(d)<order.get(m)))bad.push([m,d]);
 need("108 distinct provider order entries",order.size===108&&P.topological_order.length===108&&[...seen].every(x=>order.has(x)));
 need("every actual imported provider precedes its consumer",bad.length===0,{actual_provider_edges:Object.values(actual).flat().filter(x=>x.startsWith("P196.")).length,violations:bad});
 need("full order adds exactly the one new module",eq(P.full_graph_order,[...P.topological_order,target]));
 need("old standalone89414 same exact108 selection",eq(Object.keys(P.providers).sort(),Q.per_target["P196.Direct196Overflow.BEightNineFourFourteenImpossible"].provider_names.slice().sort()));
 need("historical qualifications unchanged",P.historical_fourth_gate_imputed===false&&P.canonical_adoption_imputed===false&&P.accepted_dependency_rebuilds===0&&P.accepted_dependency_replays===0);
 need("new candidate source-only",P.status==="SOURCE_ONLY_NATIVE_UNCALLED");
 const donorRows={balances:"P196.Actual196TwoFourteenOuterOneZeroFiveFamilySixteenEighteenNineBalances",obstruction:"P196.Actual196TwoFourteenOuterOneZeroFiveFamilySixteenEighteenNineObstruction",uniqueness:"P196.Actual196BSecondNongrowingRootOneNongrowingUniqueness",actual_relation:"P196.Actual196FourteenSourceEighteenZeroReturnStructure",transducer:"P196.Agent104P620Witness.PrefixInverse"};
 for(const[k,m]of Object.entries(donorRows))need("API body is the exact selected provider "+m,F[k]===F.provider_sources[m]&&same(pin(F[k]),P.providers[m].source));
 need("actual adapter namespace and selective open",F.actual_relation.includes("namespace Actual196FourteenSourceEighteenZeroReturn\n")&&s.includes("open Actual196FourteenSourceEighteenZeroReturn\n  (short_forward_nongrowing actual_nongrowing_four_relation)"));
 need("uniqueness namespace and public visibility",F.uniqueness.includes("namespace Actual196BSecondNongrowingRootOneNongrowingUniqueness\n")&&decl(F.uniqueness,"interior_nongrowing_unique").startsWith("theorem "));
 need("CP162 namespace and public open",F.balances.includes("namespace Actual196TwoFourteenOuterOneZero\n")&&F.obstruction.includes("namespace Actual196TwoFourteenOuterOneZero\n")&&s.includes("open Actual196TwoFourteenOuterOneZero\n"));

 const apiTypes={
  uniqueness:{key:"uniqueness",name:"interior_nongrowing_unique",type:"theorem interior_nongrowing_unique (p : List Nat) : ∀ (s1 s2 : List Nat) (x y : Nat), (∀ v, v ∈ p → 1 ≤ v ∧ v ≤ 17 ∧ v ≠ 9) → x < 2 → y < 2 → NoOverflow p s1 x y → NoOverflow p s2 x y → s1 = s2 "},
  mode:{key:"actual_relation",name:"short_forward_nongrowing",type:"theorem short_forward_nongrowing (v : Nat) (p : List Nat) (hv1 : 1 ≤ v) (hv9 : v ≤ 9) (hdead : ∀ s, OverflowTail p s (v+9) 1 1 → False) (q : Nat → Nat) (K : Nat) (ha : Admissible K q) (hK : p.length+1 ≤ K) (hp : wordPrefix (nextColumns q K) (p.length+1) = v :: p) : DecimalDigits.carry q K = 0 "},
  actual:{key:"actual_relation",name:"actual_nongrowing_four_relation",type:"theorem actual_nongrowing_four_relation (t L u v w x : Nat) (d : Nat → Nat) (hL : 5 ≤ L) (hd : Canonical (orbit 196 t) d L) (hp : wordPrefix (columnSum d L) 4 = [u,v,w,x]) (hmode : ∀ q K, Admissible K q → 4 ≤ K → wordPrefix (nextColumns q K) 4 = [u,v,w,x] → DecimalDigits.carry q K = 0) : ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧ nextWidth (columnSum e K) K = L ∧ (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧ DecimalDigits.carry (columnSum e K) K = 0 ∧ NoOverflow [u,v,w,x] (wordPrefix (columnSum e K) 4) 0 0 "},
  growing2262:{key:"balances",name:"five_family_equal_second_small_fourth_impossible",type:"theorem five_family_equal_second_small_fourth_impossible (v B w : Nat) (hB1 : 1 ≤ B) (hB8 : B ≤ 8) (hw : w+1 < B) (s : List Nat) (h : OverflowTail [v,B,w] s (v+9) 1 1) : False "},
  growing44124:{key:"balances",name:"five_family_four_four_twelve_growing_impossible",type:"theorem five_family_four_four_twelve_growing_impossible (v : Nat) (s : List Nat) (h : OverflowTail [4,12,v] s 13 1 1) : False "},
  terminal1131:{key:"obstruction",name:"actual_five_family_one_one_three_one_impossible",type:"theorem actual_five_family_one_one_three_one_impossible (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L) (hd : Canonical (orbit 196 t) d L) (hp : wordPrefix (columnSum d L) 4 = [1,1,3,1]) : False "}
 };
 for(const v of Object.values(apiTypes))need("complete accepted public API "+v.name,compact(decl(F[v.key],v.name))===compact(v.type));
 need("exact accepted carry and lowDigit definitions",F.transducer.includes("def carry (a x : Nat) : Nat := (a + x) / 10\n\ndef lowDigit (a x : Nat) : Nat := (a + x) % 10"));
 need("NoOverflow constructor exact carry direction",compact(F.transducer).includes(compact("(ha : a < 19) (hz : z < 2) (hy : carry a z = y) (hv : v = lowDigit a x + lowDigit a z) (tail : NoOverflow p s (carry a x) z) : NoOverflow (v :: p) (a :: s) x y")));
 const refs=[{name:"two_two_six_two_reference",output:[2,2,6,2],source:[1,1,3,1]},{name:"four_four_twelve_four_reference",output:[4,4,12,4],source:[2,2,6,2]}],cells=[];
 for(const r of refs){
  need("complete reference type "+r.name,compact(decl(s,r.name))===compact("private theorem "+r.name+" : NoOverflow ["+r.output.join(",")+"] ["+r.source.join(",")+"] 0 0 "));
  const start=s.indexOf("private theorem "+r.name),next=s.indexOf("\nprivate theorem ",start+1),body=s.slice(start,next<0?s.length:next);
  need("four explicit cons and nil reference "+r.name,eq([...body.matchAll(/NoOverflow\.cons \(a:=(\d+)\) \(z:=(\d+)\)/g)].map(x=>[+x[1],+x[2]]),r.source.map(x=>[x,0]))&&body.includes("exact NoOverflow.nil _ _"));
  let x=0,y=0;
  for(let i=0;i<4;i++){const aa=r.source[i],z=0,v=r.output[i],reverse=Math.floor((aa+z)/10),lowNext=Math.floor((aa+x)/10),emitted=(aa+x)%10+(aa+z)%10;
   const row={reference:r.name,index:i,a:aa,x,y,z,v,reverse,lowNext,emitted};cells.push(row);
   need("closed reference cell "+r.name+"["+i+"]",aa<19&&z<2&&reverse===y&&emitted===v,row);x=lowNext;y=z;
  }
  need("all output cells in accepted uniqueness domain "+r.name,r.output.every(v=>1<=v&&v<=17&&v!==9));
 }
 need("accepted uniqueness used exactly twice",count(s,"exact interior_nongrowing_unique ")===2&&s.includes("interior (by decide) (by decide) h two_two_six_two_reference")&&s.includes("interior (by decide) (by decide) h four_four_twelve_four_reference"));
 need("2262 exact growing-side arguments and arithmetic",1<=2&&2<=9&&1<=6&&6<=8&&2+1<6&&s.includes("five_family_equal_second_small_fourth_impossible 2 6 2\n        (by decide) (by decide) (by decide)"));
 need("44124 exact growing-side fourth argument",1<=4&&4<=9&&s.includes("five_family_four_four_twelve_growing_impossible 4"));
 need("both local mode adapters use4<=K",count(s,"q K ad (by change 4≤K; exact fit) image")===2);
 need("exact actual2262 predecessor application",s.includes("actual_nongrowing_four_relation t L 2 2 6 2 d room can head mode"));
 need("exact actual44124 predecessor application",s.includes("actual_nongrowing_four_relation t L 4 4 12 4 d room can head mode"));
 need("one complete actual tuple per new theorem",count(s,"obtain ⟨r,R,canR,width,_next,_map,_zero,ng⟩ :=")===2);
 need("SAME1131 terminal source, width and clock",s.includes("exact actual_five_family_one_one_three_one_impossible (t-1) R r\n    (by omega) canR (two_two_six_two_nongrowing_source _ ng)"));
 need("SAME2262 predecessor source, width and clock",s.includes("exact actual_two_two_six_two_impossible (t-1) R r (by omega) canR\n    (four_four_twelve_four_nongrowing_source _ ng)"));
 need("no new existential reselection or entry case restriction",count(s,"actual_nongrowing_four_relation t L ")===2&&!/Classical\.choose|choose |\bby_contra\b|\bby_cases\b/.test(clean(s)));
 for(const[k,resultKey]of [["balances","balances_original_result"],["obstruction","obstruction_original_result"]]){
  const m=donorRows[k],row=P.providers[m],native=JSON.parse(F[resultKey]),binding=B.rows.find(x=>x.module===m),receipt=RP.providers.find(x=>x.module===m);
  need("entire retained CP162 binding "+k,eq(row.authority.original_record,binding));
  need("original accepted source/object/result "+k,native.status==="PASSED"&&same(native.target.source,row.source)&&same(native.object,row.object)&&same(pin(F[resultKey]),binding.original_result));
  need("exact original three successful stages "+k,eq(native.stages.map(x=>x.name),["strict-build","official-replay","imported-audit"])&&native.stages.every(x=>x.exit_code===0&&x.wall_timeout===false&&x.status==="passed"));
  need("original1210s/1200s/8GiB/one-thread retained "+k,native.stages.every(x=>x.limits.wall_seconds===1210&&x.limits.cpu_seconds===1200&&x.limits.address_space_bytes===8589934592&&x.limits.threads===1));
  need("original same-object/inputs and no supplier work "+k,native.same_object_unchanged===true&&native.input_files_unchanged===true&&native.provider_compilations===0&&native.provider_replays===0);
  need("later duplicate011 disclosure with zero new credit "+k,binding.subsequent_duplicate_source_runs===1&&binding.original_primary_acceptance_unchanged===true&&B.duplicate_correction.mathematical_credit===0&&same(binding.duplicate_execution_incident,B.duplicate_correction.incident));
  need("restoration receipt exact pair and three-gate qualification "+k,receipt&&same(receipt.source,row.source)&&same(receipt.object,row.object)&&receipt.original_gate_count===3&&receipt.historical_fourth_gate_imputed===false&&receipt.canonical_adoption_imputed===false);
 }
 const pub=JSON.parse(F.publication);
 need("author publication exact four bodies and source-only",pub.files.length===4&&eq(pub.files.map(x=>x.git_blob),["source","audit","plan","author"].map(k=>E[k].blob))&&pub.native_calls===0&&pub.status==="SOURCE_ONLY_PUBLISHED_NOT_NATIVE");
 const failures=checks.filter(x=>!x.passed),notes=[{id:"M1",severity:"nonblocking_metadata_wording",text:"The plan qualification says 'new two target modules'. Its exact target object and graph contain one new module with two public endpoints. Counts108/109 are correct. This wording does not change the source, audit or graph; the original plan is retained."}];
 return{schema:"p196.two-two-six-two.independent-static-review.v1",status:failures.length?"FINDINGS":"PASS_SOURCE_API_SCOPE",reviewer:"/root/lean_environment/retained169_scope_check",source_author:"/root",summary:{executed_static_checks:checks.length,static_failures:failures.length,whole_input_bodies:118,actual_provider_source_bodies:108,actual_import_edges:Object.values(actual).flat().filter(x=>x.startsWith("P196.")).length,metadata_notes:notes.length},checks,failures,notes,apiTypes,reference_cells:cells,scope:{modules:1,full_theorems:2,predicates:0,axiom_endpoints:2,providers:108,p196_nodes:109,standard_roots:["Std"]},actions:{native_calls:0,accepted_proof_replays:0,provider_rebuilds:0,provider_object_reads:0,transition_searches:0,closed_reference_cells_checked:8,host_calls:0,candidate_mutations:0}};
}
