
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


function independentReview(I) {
  const pin = s => ({bytes:utf8(s).length,sha256:sha256(utf8(s)),git_blob:gitBlob(utf8(s))});
  const compact = s => s.replace(/\s+/g,"");
  const same = (a,b) => JSON.stringify(a)===JSON.stringify(b);
  const checks=[];
  const ck=(id,pass,detail)=>checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
  const manifest=JSON.parse(I.author_reproduction.raw), M=I.members;
  const S=M["GroupThreeXPrefixPredecessor.lean"], A=M["ImportedAudit.lean"];
  const B=JSON.parse(M["BUILD_INPUTS.json"]), AI=JSON.parse(M["INPUTS.json"]);
  const E=JSON.parse(M["ENDPOINTS.json"]), AR=JSON.parse(M["AUTHOR_REPORT.json"]);
  const F=I.foundation.raw,D=I.helper_donor.raw;
  const full="P196.Direct196Nongrowth.GroupThreeXPrefixPredecessor";
  const names=["nongrowing_predecessor_prefix","growing_predecessor_prefix"];
  function decl(raw,marker) {
    const at=raw.indexOf(marker);
    if(at<0) throw Error("Missing declaration "+marker);
    const start=at+marker.length, tail=raw.slice(start);
    const m=/\s*:=/.exec(tail);
    if(!m) throw Error("Missing proof delimiter "+marker);
    const delim=start+m.index;
    const after=raw.slice(delim+ m[0].length);
    const stop=after.search(/\n(?:private theorem |theorem |example(?:\s|$)|#print axioms|end )/);
    return {header:raw.slice(start,delim).trim(),body:(stop<0?after:after.slice(0,stop)).trim(),offset:at};
  }
  function header(h) {
    let at=0;const binders=[];
    while(true) {
      while(/\s/.test(h[at]||"")&&at<h.length)at++;
      if(h[at]!=="(")break;
      const begin=at;let depth=0;
      do {if(h[at]==="(")depth++;if(h[at]===")")depth--;at++;}while(at<h.length&&depth);
      if(depth)throw Error("Unbalanced binder");
      const body=h.slice(begin+1,at-1), colon=body.indexOf(":");
      if(colon<0)throw Error("Untyped binder");
      binders.push({names:body.slice(0,colon).trim().split(/\s+/),type:body.slice(colon+1).trim()});
    }
    const rest=h.slice(at).trim();
    if(!rest.startsWith(":"))throw Error("Missing result colon");
    return {binders,names:binders.flatMap(x=>x.names),result:rest.slice(1).trim()};
  }
  function theoremRaw(raw,name) {
    const m=raw.indexOf("private theorem "+name);
    const n=m<0?raw.indexOf("theorem "+name):m;
    if(n<0)throw Error("Missing helper "+name);
    const after=raw.slice(n), stop=after.slice(1).search(/\n(?:private theorem |theorem |#print axioms|end )/);
    return (stop<0?after:after.slice(0,stop+1)).trim();
  }
  ck("repository",I.repository==="taco-jpg/p196-algorithm");
  ck("source_status",I.source_status==="SOURCE_ONLY_UNCOMPILED");
  ck("manifest_pin",["bytes","sha256","git_blob"].every(k=>pin(I.author_reproduction.raw)[k]===I.author_reproduction.pin[k]));
  ck("manifest_ten_members",Object.keys(manifest.files).length===10&&Object.keys(M).length===10);
  for(const [name,p] of Object.entries(manifest.files)){
    const got=pin(M[name]);ck("member_pin:"+name,same(got,p),got);
  }
  ck("source_immutable",pin(S).git_blob==="e5731216bd821564a1c704d19e0362e6a25922c5");
  ck("audit_immutable",pin(A).git_blob==="6b2ed1b2d33c7bc79eb0ec06e1021a803f1b80b0");
  ck("foundation_pin",same(pin(F),I.foundation.pin)&&pin(F).git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
  ck("donor_pin",same(pin(D),I.helper_donor.pin)&&pin(D).git_blob==="f73508414d8c72fc3285af14bd559b98bd1c5f58");
  ck("input_source_exact",AI.source===S);
  ck("input_audit_exact",AI.audit===A);
  ck("input_foundation_exact",AI.foundation===F);
  ck("input_endpoints_exact",same(AI.endpoints,E));
  ck("source_import",same(S.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums"]));
  ck("audit_import",same(A.match(/^import .+$/gm),["import "+full]));
  for(const [label,raw] of [["source",S],["audit",A]]) {
    ck(label+"_opens",raw.includes("open DecimalDigits FoldedDecimal DecimalZeroGap"));
    for(const line of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])
      ck(label+"_option:"+line,raw.includes(line));
    const clean=raw.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
    ck(label+"_no_holes",!/\b(sorry|admit|sorryAx|native_decide|run_tac|unsafe)\b/.test(clean));
    ck(label+"_no_custom_axioms",!/(^|\n)\s*(private\s+)?axiom\b/.test(clean));
    ck(label+"_axiom_requests",same(raw.match(/^#print axioms .+$/gm),names.map(n=>"#print axioms "+full+"."+n)));
  }
  ck("source_namespace",S.includes("namespace "+full)&&S.trim().endsWith("end "+full));
  ck("only_two_public_endpoints",same([...S.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),names));
  ck("seven_local_helpers",same([...S.matchAll(/^private theorem (\w+)/gm)].map(m=>m[1]),["ng_emission","ng_relation","low_bounds","back_bounds","low_bit","back_bit","g_relation"]));
  ck("literal_six_helper_block",S.includes(B.literal_helpers)&&AI.literal_helpers===B.literal_helpers);
  const ds=D.indexOf("private theorem ng_emission"),de=D.indexOf("private theorem small_column_carries",ds);
  ck("literal_donor_slice",ds>=0&&de>ds&&D.slice(ds,de)===B.literal_helpers);
  const helperPins={};
  for(const name of ["ng_emission","ng_relation","low_bounds","back_bounds","low_bit","back_bit"]){
    const own=theoremRaw(S,name),old=theoremRaw(D,name);
    ck("whole_helper:"+name,own===old);helperPins[name]=pin(own);
  }
  const expectedGrowth=`private theorem g_relation (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi0 : 0 < i) (hi : i < L) (hg : carry q L = 1) :
    nextColumns q L i + 10 * (carry q (i+1) + backCarry q L (i-1)) =
      q i + q (i-1) + carry q i + backCarry q L i := by
  have he := next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hg
  have hind : L - i + 1 = L - (i-1) := by omega
  simpa only [backCarry, hind] using he`;
  ck("growth_helper_exact",theoremRaw(S,"g_relation")===expectedGrowth);
  helperPins.g_relation=pin(theoremRaw(S,"g_relation"));
  const foundationRequired={
    admissible:`def Admissible (L : Nat) (q : Nat → Nat) : Prop :=
  0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧
  (∀ i, i < L → q i = q (L - 1 - i)) ∧
  (∀ i, i < L → i = L - 1 - i → q i % 2 = 0)`,
    backCarry:`def backCarry (q : Nat → Nat) (L i : Nat) : Nat := carry q (L - i)`,
    backOutput:`def backOutput (q : Nat → Nat) (L i : Nat) : Nat := output q (L - 1 - i)`,
    column:`theorem column_equation (q : Nat → Nat) (i : Nat) :
    output q i + 10 * carry q (i + 1) = q i + carry q i := by`,
    back_column:`theorem back_column_equation (q : Nat → Nat) (L i : Nat)
    (hs : ∀ j, j < L → q j = q (L - 1 - j)) (hi : i < L) :
    backOutput q L i + 10 * backCarry q L i = q i + backCarry q L (i + 1) := by`,
    bound:`theorem carry_bounded (q : Nat → Nat) (L : Nat)
    (hq : ∀ i, i < L → q i ≤ 18) :
    ∀ i, i ≤ L → carry q i ≤ 1 := by`,
    output:`theorem output_bounded (q : Nat → Nat) (i : Nat) : output q i ≤ 9 := by`,
    growing_outer:`theorem next_column_overflow_outer (q : Nat → Nat) (L : Nat)
    (hL : 0 < L) (hc : carry q L = 1) :
    nextColumns q L 0 + 10 * carry q 1 = q 0 + 1 := by`,
    growing_interior:`theorem next_column_overflow_interior (q : Nat → Nat) (L i : Nat)
    (hi0 : 0 < i) (hi : i < L)
    (hs : ∀ j, j < L → q j = q (L - 1 - j))
    (hc : carry q L = 1) :
    nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i + 1)) =
      q i + q (i - 1) + carry q i + carry q (L - i) := by`
  };
  for(const [n,s] of Object.entries(foundationRequired))ck("foundation_public:"+n,F.includes(s),pin(s));
  const expectedResult=[
`[q 0,q 1,q 2,q 3,q 4,q 5] = [5,2,16,5,2,4] ∧
[carry q 0,carry q 1,carry q 2,carry q 3,carry q 4,carry q 5,carry q 6] = [0,0,0,1,0,0,0] ∧
[backCarry q L 0,backCarry q L 1,backCarry q L 2,backCarry q L 3,backCarry q L 4,backCarry q L 5,backCarry q L 6] = [0,0,1,0,0,0,1]`,
`backCarry q L 2 ≤ 1 ∧
[q 0,q 1,q 2,q 3,q 4,q 5] = [9,15,6+9*backCarry q L 2,14,9,9] ∧
[carry q 0,carry q 1,carry q 2,carry q 3,carry q 4,carry q 5,carry q 6] = [0,0,1,backCarry q L 2,1,1,1] ∧
[backCarry q L 0,backCarry q L 1,backCarry q L 2,backCarry q L 3,backCarry q L 4,backCarry q L 5,backCarry q L 6] = [1,1,backCarry q L 2,1,0,0,0] ∧
backOutput q L 5 = 9`];
  const auditParts=[...A.matchAll(/^example\b/gm)].map(x=>x.index);
  ck("two_full_audits",auditParts.length===2);
  const declared=[];
  for(let g=0;g<2;g++){
    const n=names[g],sd=decl(S,"theorem "+n),ad=decl(A.slice(auditParts[g]),"example");
    const sh=header(sd.header),ah=header(ad.header);
    ck(n+"_source_audit_whole_header",compact(sd.header)===compact(ad.header));
    ck(n+"_six_arguments",same(sh.names,["q","L","ha","hL","hg","hp"])&&same(ah.names,sh.names));
    const wantedTypes=["Nat → Nat","Nat","Admissible L q","6 ≤ L","carry q L = "+g,
      "[nextColumns q L 0,nextColumns q L 1,nextColumns q L 2,nextColumns q L 3,nextColumns q L 4,nextColumns q L 5] = [10,5,12,11,4,9]"];
    ck(n+"_exact_domain",same(sh.binders.map(b=>compact(b.type)),wantedTypes.map(compact)));
    ck(n+"_whole_result",compact(sh.result)===compact(expectedResult[g]));
    ck(n+"_metadata_result",compact(E.return_types[n])===compact(sh.result));
    ck(n+"_audit_exact_application",compact(ad.body)==="@"+full+"."+n+"qLhahLhghp");
    ck(n+"_no_extra_result_premise",!/[→∀∃]/.test(sh.result));
    ck(n+"_six_target_equalities",(sd.body.match(/rcases List\.cons\.inj hp/g)||[]).length===5&&sd.body.includes("have hn5 := (List.cons.inj hp).1"));
    ck(n+"_actual_outer",(sd.body.includes("have hl0 : carry q 0 = 0 := rfl"))&&sd.body.includes("have hb0 : backCarry q L 0 = "+g));
    for(let i=0;i<6;i++){
      const next=i+1;
      ck(n+"_q_bound_"+i,sd.body.includes(`have hqBound${i} : q ${i} ≤ 18 := ha.2.2.1 ${i} (by omega)`));
      ck(n+"_binary_bounds_"+i,sd.body.includes(`have hlBound${next} := low_bit q L ${next} ha (by omega)`)&&sd.body.includes(`have hbBound${next} := back_bit q L ${next} ha`));
      ck(n+"_normalized_low_"+i,compact(sd.body).includes(compact(`change 10 * carry q ${next} ≤ q ${i} + carry q ${i} ∧ q ${i} + carry q ${i} ≤ 10 * carry q ${next} + 9 at hlFrame${i}`)));
      ck(n+"_normalized_back_"+i,compact(sd.body).includes(compact(`change 10 * backCarry q L ${i} ≤ q ${i} + backCarry q L ${next} ∧ q ${i} + backCarry q L ${next} ≤ 10 * backCarry q L ${i} + 9 at hbFrame${i}`)));
      if(g===0)ck(n+"_normalized_balance_"+i,compact(sd.body).includes(compact(`change nextColumns q L ${i} + 10 * (carry q ${next} + backCarry q L ${i}) = 2 * q ${i} + carry q ${i} + backCarry q L ${next} at he${i}`)));
      else if(i===0)ck(n+"_outer_api",sd.body.includes("have he0 := next_column_overflow_outer q L ha.1 hg"));
      else ck(n+"_normalized_balance_"+i,compact(sd.body).includes(compact(`change nextColumns q L ${i} + 10 * (carry q ${next} + backCarry q L ${i-1}) = q ${i} + q ${i-1} + carry q ${i} + backCarry q L ${i} at he${i}`)));
      ck(n+"_target_rewrite_"+i,sd.body.includes(`rw [hn${i}] at he${i}`));
    }
    declared.push({name:n,arity:sh.names.length,whole_header:sd.header,source_offset:sd.offset,audit_application:ad.body});
  }
  ck("endpoints_metadata",E.module===full&&E.full_endpoints===2&&same(E.arities,[6,6])&&same(E.names,names));
  const ng=decl(S,"theorem "+names[0]).body,gg=decl(S,"theorem "+names[1]).body;
  const qng=[5,2,16,5,2,4], lng=[0,0,0,1,0,0,0], bng=[0,0,1,0,0,0,1],target=[10,5,12,11,4,9];
  const cell=(q,l,b,lp,bp)=>10*lp<=q+l&&q+l<=10*lp+9&&10*b<=q+bp&&q+bp<=10*b+9;
  const micro=[];
  for(let i=0;i<6;i++){
    const rows=[];
    for(let q=0;q<=18;q++)for(let lp=0;lp<2;lp++)for(let bp=0;bp<2;bp++)
      if(cell(q,lng[i],bng[i],lp,bp)&&target[i]+10*(lp+bng[i])===2*q+lng[i]+bp)rows.push({q,low_next:lp,back_next:bp});
    ck("NG_scalar_implication_"+i,same(rows,[{q:qng[i],low_next:lng[i+1],back_next:bng[i+1]}]),rows);
    ck("NG_assertion_"+i,compact(ng).includes(compact(`have hs${i} : q ${i} = ${qng[i]} ∧ carry q ${i+1} = ${lng[i+1]} ∧ backCarry q L ${i+1} = ${bng[i+1]} := by omega`)));
    micro.push({kind:"nongrowing",column:i,input:{target:target[i],low:lng[i],back:bng[i]},rows});
  }
  const grow=[];
  let r=[];
  for(let q=0;q<=18;q++)for(let lp=0;lp<2;lp++)for(let bp=0;bp<2;bp++)
    if(cell(q,0,1,lp,bp)&&10+10*lp===q+1)r.push({q,lp,bp});
  ck("G_outer_scalar",same(r,[{q:9,lp:0,bp:1}]),r);grow.push({column:0,rows:r});
  r=[];
  for(let q=0;q<=18;q++)for(let lp=0;lp<2;lp++)for(let h=0;h<2;h++)
    if(cell(q,0,1,lp,h)&&5+10*(lp+1)===q+9+1)r.push({q,lp,h});
  ck("G_column1_scalar",r.length===2&&r.every(x=>x.q===15&&x.lp===1),r);grow.push({column:1,rows:r});
  r=[];
  for(let h=0;h<2;h++)for(let q=0;q<=18;q++)for(let lp=0;lp<2;lp++)for(let bp=0;bp<2;bp++)
    if(cell(q,1,h,lp,bp)&&12+10*(lp+1)===q+15+1+h)r.push({h,q,lp,bp});
  ck("G_column2_correlated_scalar",r.length===4&&r.every(x=>x.q===6+9*x.h&&x.lp===x.h),r);grow.push({column:2,rows:r});
  r=[];
  for(let h=0;h<2;h++)for(let b3=0;b3<2;b3++)for(let q=0;q<=18;q++)for(let lp=0;lp<2;lp++)for(let b4=0;b4<2;b4++)
    if(cell(q,h,b3,lp,b4)&&11+10*(lp+h)===q+(6+9*h)+h+b3)r.push({h,b3,q,lp,b4});
  ck("G_column3_parameter_scalar",r.length===8&&r.every(x=>x.q===5+9*x.b3&&x.lp===x.b3),r);grow.push({column:3,rows:r});
  r=[];
  for(let h=0;h<2;h++)for(let b3=0;b3<2;b3++)for(let b4=0;b4<2;b4++)for(let q=0;q<=18;q++)for(let lp=0;lp<2;lp++)for(let b5=0;b5<2;b5++)
    if(cell(q,b3,b4,lp,b5)&&4+10*(lp+b3)===q+(5+9*b3)+b3+b4)r.push({h,b3,b4,q,lp,b5});
  ck("G_column4_scalar",r.length===2&&r.every(x=>x.b3===1&&x.b4===0&&x.q===9&&x.lp===1&&x.b5===0),r);grow.push({column:4,rows:r});
  r=[];
  for(let h=0;h<2;h++)for(let q=0;q<=18;q++)for(let lp=0;lp<2;lp++)for(let bp=0;bp<2;bp++)
    if(cell(q,1,0,lp,bp)&&9+10*lp===q+9+1)r.push({h,q,lp,bp});
  ck("G_column5_scalar",r.length===2&&r.every(x=>x.q===9&&x.lp===1&&x.bp===0),r);grow.push({column:5,rows:r});
  const gClaims=[
"have hs0 : q 0 = 9 ∧ carry q 1 = 0 ∧ backCarry q L 1 = 1 := by omega",
"have hs1 : q 1 = 15 ∧ carry q 2 = 1 := by omega",
"have hq2 : q 2 = 6 + 9 * backCarry q L 2 := by omega",
"have hl3 : carry q 3 = backCarry q L 2 := by omega",
"have hq3param : q 3 = 5 + 9 * backCarry q L 3 := by omega",
"have hl4param : carry q 4 = backCarry q L 3 := by omega",
"have hs4 : q 4 = 9 ∧ carry q 5 = 1 ∧ backCarry q L 3 = 1 ∧ backCarry q L 4 = 0 ∧ backCarry q L 5 = 0 := by omega",
"have hq3 : q 3 = 14 := by omega",
"have hl4 : carry q 4 = 1 := by omega",
"have hs5 : q 5 = 9 ∧ carry q 6 = 1 ∧ backCarry q L 6 = 0 := by omega"
];
  for(let i=0;i<gClaims.length;i++)ck("growing_exact_omega_claim_"+i,compact(gg).includes(compact(gClaims[i])));
  ck("delayed_reflected_output_derived",gg.includes("have hDelayed : backOutput q L 5 = 9 := by")&&gg.includes("have h := back_column_equation q L 5 ha.2.2.2.1 (by omega)"));
  ck("delayed_output_equation",9+10*0===9+0);
  ck("growing_actual_bit_in_tuple",compact(gg).includes(compact("exact ⟨hbBound2, by rw [hq0,hq1,hq2,hq3,hq4,hq5], by rw [hl0,hl1,hl2,hl3,hl4,hl5,hl6], by rw [hb0,hb1,hb3,hb4,hb5,hb6], hDelayed⟩")));
  ck("nongrowing_whole_tuple",compact(ng).includes(compact("exact ⟨by rw [hq0,hq1,hq2,hq3,hq4,hq5], by rw [hl0,hl1,hl2,hl3,hl4,hl5,hl6], by rw [hb0,hb1,hb2,hb3,hb4,hb5,hb6]⟩")));
  const profiles=[{g:0,q:qng,low:lng,back:bng},...[0,1].map(h=>({g:1,h,q:[9,15,6+9*h,14,9,9],low:[0,0,1,h,1,1,1],back:[1,1,h,1,0,0,0]}))];
  for(let p=0;p<profiles.length;p++){
    const x=profiles[p],lo=[],bo=[];
    for(let i=0;i<6;i++){
      const l=x.q[i]+x.low[i]-10*x.low[i+1],b=x.q[i]+x.back[i+1]-10*x.back[i];
      lo.push(l);bo.push(b);
      ck("profile_"+p+"_carry_bounds_"+i,cell(x.q[i],x.low[i],x.back[i],x.low[i+1],x.back[i+1])&&l>=0&&l<=9&&b>=0&&b<=9);
      const emitted=x.g===0?l+b:i===0?l+1:l+bo[i-1];
      ck("profile_"+p+"_actual_emission_"+i,emitted===target[i],{low_output:l,back_output:b,emitted});
    }
    x.low_outputs=lo;x.back_outputs=bo;
    if(x.g)ck("profile_"+p+"_backOutput5",bo[5]===9&&x.h===x.back[2]&&x.q[2]===6+9*x.back[2]&&x.low[3]===x.back[2]);
  }
  const prior=AI.old_row;
  ck("saved_three_profile_record",same(prior,B.old_data_authority.literal_row)&&same(prior,E.old_data_authority.literal_row)&&same(prior,AI.old_data_authority.literal_row));
  ck("saved_data_authority",AI.old_data_authority.report==="d9bebbf2c2f5cacd14ff1fb0640c4ede379f42ff");
  ck("saved_target",same(prior.X,target));
  ck("saved_profile_count",prior.earlier.length===3);
  for(let i=0;i<3;i++){
    const p=profiles[i],old=prior.earlier[i];
    ck("saved_profile_complete_"+i,same(old.Y,p.q)&&Number(old.growing)===p.g&&same(old.low_carry_0_through_6,p.low)&&same(old.back_carry_0_through_6,[p.back]));
  }
  ck("author_report_only_bound",AR.passed===123&&AR.failed===0&&AR.findings_count===5);
  ck("author_manifest_scope",manifest.full_endpoints===2&&same(manifest.arities,[6,6])&&manifest.native===0&&manifest.old_census_replayed===false);
  ck("no_global_or_actual_claim",!/\b(actual196|Canonical|orbit|rank)\b/.test(declared.map(x=>x.whole_header).join("\n")));
  const findings=[
    "Both six-argument public domains and complete results match the separately imported full audits and metadata; no premise is hidden in a shorthand predicate.",
    "The only imported module is the exact Foundation; all six reused private helpers are copied locally, byte-for-byte from the held f735 donor.",
    "The growing balance wrapper uses the public interior-overflow theorem and the explicit natural-subtraction identity under 0<i<L.",
    "Admissible supplies width positivity, coefficient bounds and actual reflection. Coefficients0..5 and low carries1..6 are covered by 6<=L.",
    "Every theorem-column inequality and emission equation has an explicit normalized numeral-index change before its main omega inference.",
    "Six nongrowing single-column implications force the complete unique prefix and both seven-carry traces.",
    "The growing intermediate column3 is kept parameterized until column4 forces its reflected carry to1; the proof does not discard that intermediate alternative prematurely.",
    "The growing parameter is the actual backCarry q L2. It controls both q2=6+9*bit and carry q3=bit, and both values remain represented.",
    "The final growing reflected output is derived from the public back-column equation with q5=9, back5=0 and back6=0.",
    "The independent DATA checks certify each bounded linear implication and the three complete supplied traces. They do not execute the author builder/checker or the historical census.",
    "The old d9beb data is used only as a pinned comparison row; neither its finite-rank producer nor the old711 search is rerun.",
    "The source proves a necessary inverse-prefix restriction. It does not assert actual196 occurrence, whole-history realization or nine-prefix impossibility.",
    "No Lean compiler, checker, provider original, host process, workflow or ref operation is performed. Compilation, axiom output and resource behavior remain pending.",
    "All original ten bodies, exact Foundation and literal helper donor are retained in the independent inputs. The original author report is bound as history, not used as the independent verdict."
  ];
  const failed=checks.filter(x=>!x.pass);
  return {schema:"p196-first-six-inverse-independent-review-v1",status:failed.length?"FAIL":"PASS_SOURCE_ONLY",source_status:"SOURCE_ONLY_UNCOMPILED",source:pin(S),audit:pin(A),input:pin(JSON.stringify(I,null,2)+"\n"),author_reproduction:I.author_reproduction.pin,full_endpoints:2,arities:[6,6],declared,helper_pins:helperPins,foundation_interfaces:foundationRequired,per_column_certificates:{nongrowing:micro,growing:grow},profiles,checks,passed:checks.length-failed.length,failed:failed.length,findings,findings_count:findings.length,operations:{old_census:0,author_builder:0,author_checker:0,host:0,native:0,provider_original:0,ref:0},reviewer_changes:[{scope:"checker only",initial_checker:"8514782530f731202f1b220ebeb332430da4ba0c",initial_report:"c80d15164b19bc0c0aa4654341bbd34cc775a6e9",issue:"The manifest pin compared object insertion order with JSON.stringify; all three digest values already matched.",correction:"Compare the three named pin fields independently; no authoritative source or input was changed."}],source_changes:[]};
}
