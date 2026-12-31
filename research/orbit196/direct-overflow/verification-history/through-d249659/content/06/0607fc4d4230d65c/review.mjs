function utf8(s){const o=[];for(let i=0;i<s.length;i++){let c=s.charCodeAt(i);if(c>=0xd800&&c<=0xdbff){const d=s.charCodeAt(i+1);if(d>=0xdc00&&d<=0xdfff){c=0x10000+((c-0xd800)<<10)+(d-0xdc00);i++;}else c=0xfffd;}else if(c>=0xdc00&&c<=0xdfff)c=0xfffd;if(c<128)o.push(c);else if(c<2048)o.push(192|(c>>6),128|(c&63));else if(c<65536)o.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else o.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return o;}
function padded(a){const n=a.length,b=a.slice();b.push(128);while(b.length%64!==56)b.push(0);const hi=Math.floor(n/0x20000000),lo=(n*8)>>>0;for(let s=24;s>=0;s-=8)b.push((hi>>>s)&255);for(let s=24;s>=0;s-=8)b.push((lo>>>s)&255);return b;}
function hex(a){return a.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function rol(x,n){return (x<<n)|(x>>>(32-n));} function ror(x,n){return (x>>>n)|(x<<(32-n));}
function sha1(data){const b=padded(data);let h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];for(let p=0;p<b.length;p+=64){const w=[];for(let i=0;i<16;i++)w[i]=(b[p+4*i]<<24)|(b[p+4*i+1]<<16)|(b[p+4*i+2]<<8)|b[p+4*i+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,c,d,e,f]=h;for(let i=0;i<80;i++){let q,k;if(i<20){q=(c&d)|(~c&e);k=0x5a827999;}else if(i<40){q=c^d^e;k=0x6ed9eba1;}else if(i<60){q=(c&d)|(c&e)|(d&e);k=0x8f1bbcdc;}else{q=c^d^e;k=0xca62c1d6;}const t=(rol(a,5)+q+f+k+w[i])|0;f=e;e=d;d=rol(c,30);c=a;a=t;}h=h.map((v,i)=>(v+[a,c,d,e,f][i])|0);}return hex(h);}
function sha256(data){const k=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];const b=padded(data);let h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];for(let p=0;p<b.length;p+=64){const w=[];for(let i=0;i<16;i++)w[i]=(b[p+4*i]<<24)|(b[p+4*i+1]<<16)|(b[p+4*i+2]<<8)|b[p+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(ror(x,7)^ror(x,18)^(x>>>3))+w[i-7]+(ror(y,17)^ror(y,19)^(y>>>10)))|0;}let[a,c,d,e,f,g,j,l]=h;for(let i=0;i<64;i++){const t1=(l+(ror(f,6)^ror(f,11)^ror(f,25))+((f&g)^(~f&j))+k[i]+w[i])|0;const t2=((ror(a,2)^ror(a,13)^ror(a,22))+((a&c)^(a&d)^(c&d)))|0;l=j;j=g;g=f;f=(e+t1)|0;e=d;d=c;c=a;a=(t1+t2)|0;}h=h.map((v,i)=>(v+[a,c,d,e,f,g,j,l][i])|0);}return hex(h);}
function pin(s){const b=typeof s==="string"?utf8(s):s;return {bytes:b.length,sha256:sha256(b),blob:sha1(utf8("blob "+b.length+"\0").concat(b))};}





function review(F,pin,E){
 const checks=[],check=(id,ok,details={})=>{checks.push({id,passed:!!ok,...details});return !!ok;},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),blob=p=>p?.git_blob||p?.blob;
 const samePin=(a,b)=>!!a&&!!b&&a.bytes===b.bytes&&a.sha256===b.sha256&&blob(a)===blob(b);
 const clean=s=>s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,""),imports=s=>Array.from(clean(s).matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm),m=>m[1]);
 const block=(s,n)=>{const m=new RegExp("^(?:private )?(?:theorem|def) "+n+"(?=\\s)","m").exec(s);if(!m)return null;const t=s.slice(m.index+m[0].length),next=/\n(?:private )?(?:theorem|def) /.exec(t);return s.slice(m.index,next?m.index+m[0].length+next.index:s.length);};
 const header=(s,n)=>block(s,n)?.split(" := by")[0];
 const cached={};for(const [path,q]of Object.entries(E)){if(typeof F[path]==="string")cached[path]=pin(F[path]);check("whole-input:"+path,samePin(cached[path],q),{pin:q});}
 const s=F["BEightNineFourNineReturn.lean"],a=F["BEightNineFourNineReturn.full1.audit.lean"],cs=clean(s),ca=clean(a),p=JSON.parse(F["dependency_plan.json"]),M=JSON.parse(F["author_path_map.json"]);
 const target="P196.Direct196Overflow.BEightNineFourNineReturn",pending="P196.Direct196Overflow.BTwoTwoSixTwoObstruction";
 check("original-map-and-count",M.schema==="p196.eight-nine-four-nine.source-packet.v1"&&M.files.length===8&&M.payload_count===8&&M.payload_bytes===856272);
 check("whole-author-payload-identities",M.files.every(r=>samePin(cached[r.path],r)));
 check("source-and-audit-unchanged",samePin(cached["BEightNineFourNineReturn.lean"],p.target.source)&&samePin(cached["BEightNineFourNineReturn.full1.audit.lean"],p.target.audit));
 check("source-author-and-status",M.source_author==="/root"&&M.status==="SOURCE_ONLY_UNCOMPILED"&&M.native_actions===0&&p.status==="SOURCE_ONLY_ONE_SUPPLIER_NATIVE_PENDING");
 check("module-and-exact-imports",p.target.module===target&&eq(imports(s),["Lean",pending,"P196.Direct196Overflow.BThirteenNineNineReturn","P196.Direct196Overflow.BSixFourteenFourteenReturn","P196.Direct196Overflow.BThreeFourNineReturn","P196.Direct196Overflow.BTenEighteenZeroNineReturn"])&&eq(imports(s),p.target.imports));
 check("audit-sole-import",eq(imports(a),[target]));
 check("explicit-options",s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false")&&s.includes("set_option maxRecDepth 20000")&&s.includes("set_option maxHeartbeats 1000000")&&a.includes("set_option autoImplicit false"));
 check("no-holes-or-native-execution",!/\b(sorry|admit|axiom|unsafe|native_decide|run_tac|run_cmd|eval|by_contra)\b/.test(cs.replace(/^#print axioms[^\n]*/gm,"")));
 check("exact-declaration-count",Array.from(cs.matchAll(/^theorem /gm)).length===1&&Array.from(cs.matchAll(/^def /gm)).length===1&&Array.from(cs.matchAll(/^private theorem /gm)).length===2&&Array.from(cs.matchAll(/^macro /gm)).length===6);
 const type=s.split("theorem previous_eight_nine_four_nine\n")[1].split(" := by")[0].trim();
 const expectedType="(t n : Nat) (d : Nat → Nat) (room : 5≤n)\n    (can : Canonical (orbit 196 t) d n)\n    (head : wordPrefix (columnSum d n) 4=[8,9,4,9]) :\n    EightNineFourNineEarlierAt t n d";
 check("public-entry-full-type",type===expectedType);
 const auditType="example :\n    ∀ (t n : Nat) (d : Nat → Nat) (_room : 5≤n)\n      (_can : Canonical (orbit 196 t) d n)\n      (_head : wordPrefix (columnSum d n) 4=[8,9,4,9]),\n      EightNineFourNineEarlierAt t n d :=\n  previous_eight_nine_four_nine";
 check("audit-full-universal-type",a.includes(auditType));
 check("audit-anonymous-predicate-signature",a.includes("example : Nat → Nat → (Nat → Nat) → Prop := EightNineFourNineEarlierAt"));
 const pred=s.split("def EightNineFourNineEarlierAt (t n : Nat) (d : Nat → Nat) : Prop :=\n")[1].split("\ntheorem previous_eight_nine_four_nine")[0].trim();
 const inverse=a.split("EightNineFourNineEarlierAt t n d ↔\n    (")[1].split(") := Iff.rfl")[0].trim();
 check("complete-literal-predicate-inverse",pred===inverse,{characters:pred.length});
 check("audit-counts",Array.from(ca.matchAll(/^example\b/gm)).length===3&&Array.from(ca.matchAll(/:= Iff\.rfl/g)).length===1);
 const endpoints=["previous_eight_nine_four_nine","EightNineFourNineEarlierAt"];
 check("source-audit-exact-axiom-endpoints",eq(Array.from(cs.matchAll(/^#print axioms (\S+)$/gm),m=>m[1]),endpoints)&&eq(Array.from(ca.matchAll(/^#print axioms (\S+)$/gm),m=>m[1]),endpoints));
 check("predicate-retains-same-current-row",pred.startsWith("Canonical (orbit 196 t) d n ∧\n  wordPrefix (columnSum d n) 4=[8,9,4,9] ∧ 8≤n ∧ 4≤t"));
 check("single-predecessor-selection",Array.from(cs.matchAll(/ZeroGapASecondActual\.previous_columns t n d/g)).length===1&&s.includes("obtain ⟨r,R,canR,next,mapR⟩"));
 check("current-clock-proves-positive-entry-time",s.includes("actual_width_five_three t n d room can")&&s.includes("ZeroGapASecondActual.previous_columns t n d (by omega) can"));
 check("physical-width-bound-before-mode",s.includes("have growthBound : nextWidth q R≤R+1")&&s.includes("have roomR : 4≤R := by omega")&&s.includes("by_cases zero : carry q R=0"));
 const sourceOf=m=>F["provider_sources/P196.Direct196Overflow."+m+".lean.txt"];
 const aliases=[
 ["accepted894NgInverse","BThirteenNineNineReturn","nongrowing_inverse_at"],
 ["accepted894NgCell","BThreeFourNineReturn","ng_cell"],
 ["accepted894ZeroNine","BTenEighteenZeroNineReturn","ng_zero_zero_nine_bit"],
 ["accepted894OneZeroNine","BThreeFourNineReturn","ng_one_zero_nine"],
 ["accepted894NgCut","BThirteenNineNineReturn","nongrowing_next_cut"],
 ["accepted894GrowingCut","BSixFourteenFourteenReturn","growing_next_cut"]];
 const aliasTypes={};for(const [macro,mod,n]of aliases){
  const exact='macro "'+macro+'" : term =>\n  pure (mkIdent (mkPrivateNameCore\n    '+String.fromCharCode(96)+'P196.Direct196Overflow.'+mod+'\n    '+String.fromCharCode(96)+'Direct196Overflow.'+mod+'.'+n+'))';
  aliasTypes[macro]=header(sourceOf(mod),n);
  check("direct-private-alias:"+macro,s.includes(exact)&&aliasTypes[macro]?.startsWith("private theorem "));
 }
 check("official-private-name-constructor",F["reference/official/Lean.PrivateName.lean.txt"].includes("def mkPrivateNameCore (mainModule : Name) (n : Name) : Name :=\n  Name.mkNum (privateHeader ++ mainModule) 0 ++ n"));
 check("cross-module-NgCell-definitional-identity",block(sourceOf("BThreeFourNineReturn"),"NgCell")===block(sourceOf("BTenEighteenZeroNineReturn"),"NgCell")&&block(sourceOf("BThreeFourNineReturn"),"NgCell")?.startsWith("private def NgCell "));
 check("zero-nine-api-bit-instantiation",aliasTypes.accepted894ZeroNine.includes("(zbit : z<2) (h : NgCell x 0 0 (9*z) a b)")&&s.includes("(q 1) (carry q 2) (carry q (K-2)) 1 (by decide) cell1"));
 check("one-zero-nine-api-retains-both",aliasTypes.accepted894OneZeroNine.includes("(x=4 ∧ a=0 ∧ b=0) ∨ (x=9 ∧ a=1 ∧ b=0)"));
 const ng=block(s,"nongrowing_eight_nine_four_nine_ports");
 check("raw-nongrowing-both-fourths",ng.includes("wordPrefix q 4=[4,4,12,4]")&&ng.includes("wordPrefix q 4=[4,4,12,9]")&&ng.includes("Or.inl")&&ng.includes("Or.inr")&&!ng.includes("actual_four_four_twelve_four_impossible"));
 check("ng-first-non-nine-inverse",ng.includes("accepted894NgInverse q K 0 8 0 0 ad"));
 check("ng-second-neutral-nine",ng.includes("accepted894NgCell q K 1 0 0 9")&&ng.includes("accepted894ZeroNine"));
 check("ng-third-non-nine-inverse",ng.includes("accepted894NgInverse q K 2 4 0 1 ad"));
 check("ng-fourth-neutral-nine",ng.includes("accepted894NgCell q K 3 1 0 9")&&ng.includes("accepted894OneZeroNine (q 3) (carry q 4) (carry q (K-4)) cell3"));
 const cells=[
 {name:"NG-outer8",x:4,lo:0,hi:0,y:8,lowNext:0,farNext:0},
 {name:"NG-second9",x:4,lo:0,hi:0,y:9,lowNext:0,farNext:1},
 {name:"NG-third4",x:12,lo:0,hi:1,y:4,lowNext:1,farNext:0},
 {name:"NG-fourth9-source4",x:4,lo:1,hi:0,y:9,lowNext:0,farNext:0},
 {name:"NG-fourth9-source9",x:9,lo:1,hi:0,y:9,lowNext:1,farNext:0}
 ];
 for(const c of cells)check("closed-cell:"+c.name,Math.floor((c.x+c.lo)/10)===c.lowNext&&Math.floor((c.x+c.farNext)/10)===c.hi&&(c.x+c.lo)%10+(c.x+c.farNext)%10===c.y,{cell:c});
 check("actual-obstruction-only-on-same-r",s.includes("BTwoTwoSixTwoObstruction.actual_four_four_twelve_four_impossible\n            (t-1) R r (by omega) canR bad")&&s.indexOf("actual_four_four_twelve_four_impossible")>s.indexOf("rcases choices with"));
 check("obstruction-exact-scope",header(sourceOf("BTwoTwoSixTwoObstruction"),"actual_four_four_twelve_four_impossible").includes("(room : 5≤L)")&&header(sourceOf("BTwoTwoSixTwoObstruction"),"actual_four_four_twelve_four_impossible").includes("wordPrefix (columnSum d L) 4=[4,4,12,4]) : False"));
 check("NG-width5-reflection",s.includes("have sizes : R=5 ∨ R=6 ∨ R=7")&&s.includes("rw [show R-1-1=3 by omega,q1,q3] at reflected")&&5-1-1===3&&4!==9);
 check("NG-width6-reflection",s.includes("rw [show R-1-2=3 by omega,q2,q3] at reflected")&&6-1-2===3&&12!==9);
 check("NG-width7-odd-center",s.includes("adR.2.2.2.2 3 (by omega) (by omega)")&&s.includes("rw [q3] at center")&&7-1-3===3&&9%2===1);
 const g=block(s,"growing_eight_nine_four_nine_ports");
 check("growing-physical-bits",["let a := carry q (K-1)","let b := carry q (K-2)","let c := carry q (K-3)","let f := carry q (K-4)"].every(x=>g.includes(x)));
 check("growing-leading-frame",g.includes("growing_four_frame 8 9 4 9")&&g.includes("change (q 0+0)/10=1"));
 for(const [i,A,B,b]of [[1,8,1,1],[2,1,3,"a"],[3,3,6,"b"]])check("growing-interior-instantiation:"+i,g.includes("growing_actual_interior_balance q K "+[i,A,B,b].join(" ")+" ad"));
 check("growing-actual-port-alignment",["K-1+1=K","K-2+1=K-1","K-3+1=K-2","K-1-1=K-2","K-1-2=K-3","K-1-3=K-4"].every(x=>g.includes(x)));
 check("growing-all-reverse-carries",["SevenColumn.carry (1+9*a) b=a","SevenColumn.carry (3+9*b) c=b","SevenColumn.carry (6+9*c) f=c"].every(x=>g.includes(x)&&pred.includes(x)));
 check("growing-family-and-tail-retained",pred.includes("wordPrefix (columnSum r R) 4=[17,1+9*a,3+9*b,6+9*c]")&&pred.includes("OverflowTail [9,4,9] (segment (columnSum r R) 1 3) 17 1 1"));
 check("growing-width4-reflection",s.includes("have sizes : R=4 ∨ R=5 ∨ R=6")&&s.includes("rw [show R-1-0=3 by omega,q0,q3] at reflected")&&4-1-0===3&&![6,15].includes(17));
 check("growing-width5-disjoint-reflection",[1,10].every(x=>![6,15].includes(x))&&5-1-1===3);
 check("growing-width6-disjoint-reflection",[3,12].every(x=>![6,15].includes(x))&&6-1-2===3);
 check("growing-mode-binary-justification",s.includes("have one : carry q R=1 := by")&&s.includes("carry_bounded q R adR.2.2.1 R (Nat.le_refl R)")&&s.includes("have width : R+1=n := by simpa [nextWidth,one] using next"));
 check("both-modes-retained",pred.includes("((carry (columnSum r R) R=0")&&pred.includes("(carry (columnSum r R) R=1")&&s.includes("Or.inl ⟨zero,width")&&s.includes("Or.inr ⟨one,width"));
 check("own-width-clauses",pred.includes("7≤R ∧ 3≤t-1")&&pred.includes("R=n ∧ 8≤R")&&pred.includes("R+1=n"));
 check("clock-only-derived-on-same-predecessor",Array.from(cs.matchAll(/actual_width_five_three \(t-1\) R r \(by omega\) canR/g)).length===2&&Array.from(cs.matchAll(/have clock : 4≤t := by omega/g)).length===2);
 check("full-map-retained",pred.includes("(∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i)")&&pred.includes("nextWidth (columnSum r R) R=n"));
 check("NoOverflow-four-trace",pred.includes("NoOverflow [8,9,4,9] (wordPrefix (columnSum r R) 4) 0 0")&&s.includes("nongrowing_prefix q R 4 [8,9,4,9] adR roomR zero image"));
 for(const x of [[0,0,0,"low1","far1"],[1,0,1,"low2","far2"],[2,1,0,"low3","far3"],[3,1,0,"low4","far4"]])check("NG-physical-cut:"+x[0],s.includes("accepted894NgCut q R "+x.slice(0,3).join(" ")+" zero "+x.slice(3).join(" ")));
 const gcuts=["accepted894GrowingCut q R 0 1 a (7+a)","accepted894GrowingCut q R 1 a b ((1+9*a+b)%10)","accepted894GrowingCut q R 2 b c ((3+9*b+c)%10)","accepted894GrowingCut q R 3 c f ((6+9*c+f)%10)"];
 for(let i=0;i<4;i++)check("G-physical-cut:"+i,s.includes(gcuts[i])&&s.includes(["one low1 far1 (by rw [q0]; omega)","one low2 far2 (by rw [q1])","one low3 far3 (by rw [q2])","one low4 far4 (by rw [q3])"][i]));
 check("growing-first-delay-bit-arithmetic",[0,1].every(a=>(17+a)%10===7+a));
 check("all-eight-cuts-in-predicate",Array.from(pred.matchAll(/actualState R /g)).length===8);
 check("NG-complete-return-tuple",s.includes("Or.inl ⟨zero,width,wide,source,low1,far1,low2,far2,low3,far3,low4,far4,\n        cut1,cut2,cut3,cut4,trace⟩"));
 check("G-complete-return-tuple",s.includes("Or.inr ⟨one,width,a,b,c,f,abit,bbit,cbit,fbit,source,low1,far1,low2,far2,\n        low3,far3,low4,far4,back1,back2,back3,cut1,cut2,cut3,cut4,tail⟩"));
 const apiTypes={};for(const [mod,names]of [
 ["P196.Direct196Overflow.ZeroGapASecondActual",["previous_columns"]],
 ["P196.Actual196FourteenSourceNineReturnSlice01",["prefix_four","image_four","growing_four_frame","nongrowing_prefix"]],
 ["P196.Actual196FourteenSourceNineReturnSlice02",["actual_width_five_three"]],
 ["P196.Actual196FourteenSourceNineReturnSlice03",["growing_actual_interior_balance"]]
 ])for(const n of names){apiTypes[n]=header(F["provider_sources/"+mod+".lean.txt"],n);check("public-api:"+n,typeof apiTypes[n]==="string"&&!apiTypes[n].startsWith("private"));}
 check("balance-bounds-applicable",apiTypes.growing_actual_interior_balance.includes("(hB : 1 ≤ B) (hB8 : B ≤ 8) (hp : p < 2)")&&[1,3,6].every(b=>1<=b&&b<=8));
 const parentPaths=["reference/parent13911_plan.json","reference/parent2262_plan.json","reference/paired89414_plan.json","reference/base140.json","reference/portable136.json"],parents=parentPaths.map(x=>JSON.parse(F[x])),merged={};let shared=0,overlap=true;
 for(const q of parents)for(const [m,r]of Object.entries(q.providers)){if(merged[m]){shared++;overlap=overlap&&samePin(r.source,merged[m].source)&&samePin(r.object,merged[m].object)&&eq(r.imports,merged[m].imports);}else merged[m]=r;}
 check("parent-reference-identities",p.exact_parent_references.every((r,i)=>samePin(cached[parentPaths[i]],r)));
 check("491-exact-shared-identities",shared===491&&p.shared_source_object_identities_checked===491&&overlap);
 check("130-existing-records-literal",Object.entries(p.providers).filter(([m])=>m!==pending).length===130&&Object.entries(p.providers).filter(([m])=>m!==pending).every(([m,r])=>eq(r,merged[m])));
 const actual={};for(const [m,r]of Object.entries(p.providers)){const path="provider_sources/"+m+".lean.txt";actual[m]=imports(F[path]);check("provider-source-imports:"+m,samePin(cached[path],r.source)&&eq(actual[m],r.imports)&&eq(actual[m],p.graph[m]));}actual[target]=imports(s);
 check("exact131-132-count",p.provider_count===131&&p.graph_count===132&&Object.keys(p.providers).length===131&&Object.keys(actual).length===132);
 const order=p.topological_order,pos=Object.fromEntries(order.map((m,i)=>[m,i]));
 check("exact-topological-node-set",order.length===132&&new Set(order).size===132&&eq([...order].sort(),Object.keys(actual).sort()));
 check("all-actual-topological-edges",Object.entries(actual).every(([m,is])=>is.every(d=>!d.startsWith("P196.")||Object.hasOwn(pos,d)&&pos[d]<pos[m])));
 const seen=new Set();function visit(m){if(!m.startsWith("P196.")||seen.has(m))return;seen.add(m);for(const d of actual[m]||[])visit(d);}visit(target);
 check("minimal-reachable-source-closure",seen.size===132&&order.every(m=>seen.has(m)));
 check("exact-provider-edge-count",Object.entries(actual).filter(([m])=>m!==target).flatMap(([,ds])=>ds).length===205&&p.actual_source_import_edges===205);
 check("only-Lean-and-Std",eq(Array.from(new Set(Object.values(actual).flat().filter(x=>!x.startsWith("P196.")))).sort(),["Lean","Std"]));
 check("no-new-namespace-collision",Object.keys(p.providers).every(m=>!F["provider_sources/"+m+".lean.txt"].includes("namespace Direct196Overflow.BEightNineFourNineReturn")));
 check("current-runtime-literal",eq(p.runtime,parents[0].runtime)&&eq(p.limits,parents[0].limits)&&eq(p.allowed_axioms,parents[0].allowed_axioms));
 const pendingRow=p.providers[pending],oldPeer=JSON.parse(F["reference/2262_peer_report.json"]),oldMap=JSON.parse(F["reference/2262_peer_map.json"]);
 check("pending-source-peer-exact",pendingRow.independent_peer_report===cached["reference/2262_peer_report.json"].blob&&pendingRow.independent_peer_map===cached["reference/2262_peer_map.json"].blob&&samePin(pendingRow.source,oldPeer.candidate.source)&&samePin(pendingRow.audit,oldPeer.candidate.audit)&&samePin(pendingRow.source_plan,oldPeer.candidate.plan));
 check("pending-peer-status-scope",oldPeer.status==="PASS_SOURCE_API_SCOPE"&&oldPeer.summary.executed_static_checks===205&&oldPeer.summary.static_failures===0&&oldPeer.assessments.length===15&&oldMap.counts.providers===108);
 check("pending-provider-no-invented-acceptance",pendingRow.object===null&&pendingRow.acceptance===null&&pendingRow.verification_status==="SOURCE_PEER_COMPLETE_NATIVE_PENDING"&&eq(p.pending_providers,[pending]));
 check("frozen-native-obligation-explicit",p.qualification.includes("Fresh actual acceptance binding is mandatory before native execution")&&M.scope.pending_native_providers.includes(pending));
 const idx=JSON.parse(F["reference/accepted1018_index.json"]),old1018=JSON.parse(F["reference/accepted1018_outcome.json"]),r1018=p.providers["P196.Direct196Overflow.BTenEighteenZeroNineReturn"],i1018=idx.accepted[0];
 check("accepted1018-index-identity",samePin(cached["reference/accepted1018_index.json"],r1018.authority.index)&&idx.status==="ONE_ACCEPTED_TARGET_SNAPSHOT"&&idx.accepted.length===1&&idx.successful_proof_actions===4);
 check("accepted1018-original-outcome-binding",samePin(cached["reference/accepted1018_outcome.json"],i1018.outcome)&&old1018.status==="SCOPED_RESEARCH_ACCEPTANCE"&&old1018.module===r1018.module&&samePin(old1018.source,r1018.source)&&samePin(old1018.object,r1018.object)&&samePin(i1018.record.source,r1018.source)&&samePin(i1018.record.object,r1018.object));
 check("accepted1018-actions-literal",eq(i1018.actions,old1018.actions)&&old1018.actions.length===4&&old1018.actions.every(x=>x.status==="passed"&&x.exit_code===0&&x.wall_timeout===false));
 check("accepted1018-not-whole-batch-credit",idx.batch_completion_status_not_asserted===true&&idx.other_target_execution_status_not_inferred===true);
 const j=JSON.parse(F["reference/accepted349_index.json"]),r349=p.providers["P196.Direct196Overflow.BThreeFourNineReturn"],q349=parents[4].providers["P196.Direct196Overflow.BThreeFourNineReturn"];
 check("accepted349-index-and-source-object",samePin(cached["reference/accepted349_index.json"],q349.authority.index)&&samePin(j.source,r349.source)&&samePin(j.audit,r349.audit)&&samePin(j.object,r349.object)&&samePin(q349.source,r349.source)&&samePin(q349.object,r349.object));
 check("accepted349-labeled-reproduction",j.status==="COMPLETE_NEW_FOUR_GATE_REPRODUCTION_EVIDENCE"&&j.prior_run_raw_records==="LOST_NOT_RECONSTRUCTED"&&j.new_mathematical_credit===false&&j.actions.length===4&&j.actions.every(x=>x.status==="passed"&&x.exit_code===0));
 for(const [tag,mod]of [["1399","BThirteenNineNineReturn"],["61414","BSixFourteenFourteenReturn"]]){
  const r=p.providers["P196.Direct196Overflow."+mod],o=JSON.parse(F["reference/"+tag+"/outcome.json"]),reg=JSON.parse(F["reference/"+tag+"/accepted.json"]),done=JSON.parse(F["reference/"+tag+"/completion.json"]);
  check("accepted-parent:"+tag,samePin(r.evidence.outcome,cached["reference/"+tag+"/outcome.json"])&&samePin(r.evidence.registry,cached["reference/"+tag+"/accepted.json"])&&samePin(r.evidence.completion,cached["reference/"+tag+"/completion.json"])&&eq(r.original_accepted_record,reg[o.module])&&samePin(o.source,r.source)&&samePin(o.object,r.object)&&samePin(o.audit,r.audit)&&o.status==="SCOPED_RESEARCH_ACCEPTANCE"&&o.actions.every(x=>x.status==="passed"&&x.exit_code===0)&&done.successful_proof_actions===4);
 }
 for(const f of ["preparation_attempt01.json","preparation_attempt02.json"]){const q=JSON.parse(F[f]);check("preserved-preparation-failure:"+f,q.status==="SOURCE_PLAN_PREPARATION_FAILURE_PRESERVED"&&q.source_changed===false&&q.native_actions===0);}
 const failures=checks.filter(x=>!x.passed);
 return{schema:"p196.eight-nine-four-nine.independent-static-review.v1",status:failures.length?"FINDINGS":"PASS_SOURCE_API_SCOPE",source_author:"/root",reviewer:"/root/lean_environment/retained169_scope_check",summary:{executed_static_checks:checks.length,static_failures:failures.length,whole_input_paths:Object.keys(E).length,provider_source_bodies:131,provider_import_edges:205,whole_p196_import_edges:207,whole_import_edges:211},checks,failures,full_public_type:type,predicate_body:pred,aliasTypes,apiTypes,closed_cells:cells,scope:{target,full_theorems:1,predicate_signatures:1,predicate_bodies:1,axiom_endpoints:2,providers:131,p196_nodes:132,standard_roots:["Lean","Std"]},pending_native_obligations:[{module:pending,source:pendingRow.source,audit:pendingRow.audit,original_frozen_status:pendingRow.verification_status,original_frozen_object:pendingRow.object,requirement:"Bind an actual accepted source/object/outcome and all required original native evidence additively before executing this new target. This source peer does not supply that acceptance."}],actions:{native_calls:0,accepted_proof_replays:0,provider_rebuilds:0,provider_object_reads:0,transition_searches:0,closed_local_cells_checked:5,host_calls:0,candidate_mutations:0},limits:["Source/API review only; no Lean elaboration or target/native acceptance is claimed.","The original frozen pending2262 fields remain unchanged. Later provider acceptance must be additive.","Existing source bodies are authenticated for identity/imports and relevant API scope, not revalidated as new mathematical proofs.","Binary objects, runtime binaries and original native log bodies were not reread or replayed by this review."]};
}
