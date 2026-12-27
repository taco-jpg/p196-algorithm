(function reviewPairedThirteen(input){
"use strict";
const U=(function(){const sha256=function sha256Text(s) {
 const b=[];for(const c of s){const n=c.codePointAt(0);if(n<128)b.push(n);else if(n<2048)b.push(192|(n>>>6),128|(n&63));else if(n<65536)b.push(224|(n>>>12),128|((n>>>6)&63),128|(n&63));else b.push(240|(n>>>18),128|((n>>>12)&63),128|((n>>>6)&63),128|(n&63));}
 const bytes=b.length,bitlen=bytes*8;b.push(128);while(b.length%64!==56)b.push(0);for(let j=7;j>=0;j--)b.push(j>=4?Math.floor(bitlen/2**(8*j))&255:(bitlen>>>8*j)&255);
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],R=(x,n)=>(x>>>n)|(x<<(32-n));
 for(let o=0;o<b.length;o+=64){const w=new Array(64);for(let j=0;j<16;j++)w[j]=((b[o+j*4]<<24)|(b[o+j*4+1]<<16)|(b[o+j*4+2]<<8)|b[o+j*4+3])>>>0;for(let j=16;j<64;j++){let a=w[j-15],z=w[j-2];w[j]=(w[j-16]+(R(a,7)^R(a,18)^(a>>>3))+w[j-7]+(R(z,17)^R(z,19)^(z>>>10)))>>>0;}
 let [a,c,d,e,f,g,h,i]=H;for(let j=0;j<64;j++){const t1=(i+(R(f,6)^R(f,11)^R(f,25))+((f&g)^((~f)&h))+K[j]+w[j])>>>0,t2=((R(a,2)^R(a,13)^R(a,22))+((a&c)^(a&d)^(c&d)))>>>0;i=h;h=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=a;a=(t1+t2)>>>0;}[a,c,d,e,f,g,h,i].forEach((v,j)=>H[j]=(H[j]+v)>>>0);}
 return {bytes,sha256:H.map(x=>x.toString(16).padStart(8,"0")).join("")};};  function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>>6),128|(n&63));else if(n<65536)a.push(224|(n>>>12),128|((n>>>6)&63),128|(n&63));else a.push(240|(n>>>18),128|((n>>>12)&63),128|((n>>>6)&63),128|(n&63));}return a;}
  function sha1(s){const b=utf8(s),n=b.length;b.push(128);while(b.length%64!==56)b.push(0);const bit=n*8;for(let i=7;i>=0;i--)b.push(Math.floor(bit/2**(i*8))&255);let a0=0x67452301,b0=0xefcdab89,c0=0x98badcfe,d0=0x10325476,e0=0xc3d2e1f0;const rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<b.length;o+=64){const w=[];for(let j=0;j<16;j++)w[j]=(b[o+4*j]<<24)|(b[o+4*j+1]<<16)|(b[o+4*j+2]<<8)|b[o+4*j+3];for(let j=16;j<80;j++)w[j]=rol(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let a=a0,c=c0,d=d0,e=e0,bb=b0;for(let j=0;j<80;j++){const f=j<20?(bb&c)|(~bb&d):j<40?bb^c^d:j<60?(bb&c)|(bb&d)|(c&d):bb^c^d;const k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6;const t=(rol(a,5)+f+e+k+w[j])|0;e=d;d=c;c=rol(bb,30);bb=a;a=t;}a0=(a0+a)|0;b0=(b0+bb)|0;c0=(c0+c)|0;d0=(d0+d)|0;e0=(e0+e)|0;}return[a0,b0,c0,d0,e0].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
  function pin(s){const p=sha256(s);return {...p,git_blob:sha1("blob "+p.bytes+"\0"+s)};}
  function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
  function compact(s){return s.replace(/\s+/g,"");}
  function occurrences(s,t){return s.split(t).length-1;}
  function replaceOne(scope,s,a,b){check(scope,"unique patch origin "+sha256(a).sha256.slice(0,12),occurrences(s,a)===1);return s.replace(a,b);}
  function declarations(s) {
    const matches=[...s.matchAll(/^(private\s+)?(theorem|def)\s+([A-Za-z0-9_'.]+)/gm)], out={};
    for(let n=0;n<matches.length;n++){
      const m=matches[n],start=m.index,limit=n+1<matches.length?matches[n+1].index:s.length;
      let end=limit;const tail=s.slice(start,limit),mark=tail.search(/^#print axioms|^end /m);if(mark>=0)end=start+mark;
      const text=s.slice(start,end).trimEnd()+"\n";let depth=0,eq=-1;
      for(let i=m[0].length;i<text.length;i++){const c=text[i];if("([{".includes(c))depth++;else if(")]}".includes(c))depth--;if(depth===0&&text.slice(i,i+2)===":="&&(m[2]==="def"||/^:=\s*by\b/.test(text.slice(i)))){eq=i;break;}}
      if(eq<0)throw Error("No top-level assignment "+m[3]);
      out[m[3]]={name:m[3],kind:m[2],private:!!m[1],text,header:text.slice(0,eq).trimEnd(),body:text.slice(eq+2),start};
    }return out;
  }
  function args(header,name){
    let p=header.indexOf(name)+name.length,a=[];
    while(p<header.length){while(/\s/.test(header[p]||""))p++;if(!"({[".includes(header[p]||"\0"))break;const st=p,open=header[p],close={"(":")","{":"}","[":"]"}[open];let depth=0;do{const c=header[p++];if(c===open)depth++;else if(c===close)depth--;}while(depth&&p<header.length);const inner=header.slice(st+1,p-1),colon=inner.indexOf(":");if(colon<0)throw Error("Missing typed binder");a.push(...inner.slice(0,colon).trim().split(/\s+/));}
    return a;
  }
return {declarations,pin,args};})();
const {pin,declarations,args}=U;

const all=[], findings={generic:[],actual:[]};
const compact=s=>s.replace(/\s+/g,"");
const count=(s,t)=>s.split(t).length-1;
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function check(scope,label,value,evidence){if(!value)throw Error(scope+": "+label);all.push({scope,label,status:"PASS",...(evidence===undefined?{}:{evidence})});}
function eq(scope,label,a,b){check(scope,label,same(a,b));}
function pinned(scope,label,text,expected){const p=pin(text);for(const k of ["bytes","sha256","git_blob"])if(expected[k]!==undefined&&p[k]!==expected[k])throw Error(scope+": "+label+" "+k);check(scope,label,true,p);return p;}
function has(scope,label,text,fragments){for(const f of fragments)if(!text.includes(f))throw Error(scope+": "+label+" missing "+f);check(scope,label,true,{fragments});}
function once(scope,label,text,old,newText){check(scope,label+" unique origin",count(text,old)===1);return text.replace(old,newText);}
function normalize(s){return s.trimEnd()+"\n";}
function bindersType(d){return d.header.slice(("theorem "+d.name).length).trim();}
function example(audit){const d=declarations(audit.replace(/^example\b/m,"theorem __audit")).__audit;if(!d)throw Error("No complete audit example");return d;}
function newFinding(scope,id,conclusion,evidence){findings[scope].push({id,conclusion,evidence});}
const g=JSON.parse(input.generic_packet_raw),a=JSON.parse(input.actual_packet_raw),parentReview=JSON.parse(input.parent_review_raw);
const inputPins={
 generic_packet:pinned("shared","complete generic packet",input.generic_packet_raw,{bytes:340948,sha256:"13512ce445b3806ca6d0abf3d508a58134348f2067bc069f048f524c3a782b6e",git_blob:"415d18b4f57c06436ce8689d6cf1e48ce63c472d"}),
 actual_packet:pinned("shared","complete actual packet",input.actual_packet_raw,{bytes:2605800,sha256:"67112702511e20f4fe5578b27389e100a1c144d45907fba1ed3d017f4da2daa5",git_blob:"129f3febf2a5a2560edbfeab3ddb317214d40d3a"}),
 parent_review:pinned("shared","existing independent complete de26 review",input.parent_review_raw,{bytes:397578,sha256:"ff1a60f9e48781a71d3152df43fbd12c2e71990741d6a45e8ccf52918af66dd2",git_blob:"01313ca483f57016692a8d751d002da56906be32"})
};
check("shared","existing parent review remains source-only PASS",parentReview.status==="PASS_SOURCE_API_MATHEMATICS_STATIC_ONLY"&&parentReview.check_count===177&&parentReview.finding_count===21);
const gf=n=>g.files[n].content,af=n=>a.files[n].content;
check("generic","complete 23-member packet",Object.keys(g.files).length===23);
check("actual","complete 26-member packet",Object.keys(a.files).length===26);
for(const [scope,p] of [["generic",g],["actual",a]])for(const [n,f] of Object.entries(p.files))pinned(scope,"exact member "+n,f.content,f);
const gs=gf(g.source_path),ga=gf(g.audit_path),as=af(a.source_path),aa=af(a.audit_path);
const G=declarations(gs),A=declarations(as),gm=JSON.parse(gf("ENDPOINTS.json")),am=JSON.parse(af("ENDPOINTS.json"));
const gn="physical_paired_thirteen_return",an="actual196_q_sixteen_five_nine_swapped_r_five_four_paired_thirteen_return";
const ge=gm.endpoints[0],ae=am.endpoints[0],GD=G[gn],AD=A[an],gex=example(ga),aex=example(aa);
for(const [scope,p,s,au,m,d,e,ex] of [["generic",g,gs,ga,gm,GD,ge,gex],["actual",a,as,aa,am,AD,ae,aex]]){
 pinned(scope,"current source",s,p.source);pinned(scope,"current full literal audit",au,p.audit);
 eq(scope,"metadata source pin",m.source,p.source);eq(scope,"metadata audit pin",m.audit,p.audit);
 eq(scope,"one public full endpoint",Object.values(declarations(s)).filter(x=>x.kind==="theorem"&&!x.private).map(x=>x.name),[e.name]);
 check(scope,"full endpoint count exact",m.full_endpoint_count===1&&p.full_endpoint_count===1);
 eq(scope,"module binding",m.module,p.module);eq(scope,"fully qualified public name",e.fully_qualified_name,p.module+"."+e.name);
 eq(scope,"actual source import list",s.match(/^import (.+)$/gm).map(x=>x.slice(7)),m.imports);
 eq(scope,"complete source type",bindersType(d),e.source_type);
 eq(scope,"complete expanded audit type",bindersType(ex),e.full_expanded_type);
 eq(scope,"all source argument names",args(d.header,d.name),e.argument_names);
 eq(scope,"all full-audit argument names",args(ex.header,ex.name),e.argument_names);
 check(scope,"source argument count",args(d.header,d.name).length===e.argument_count);
 check(scope,"one literal example",count(au,"\nexample\n")===1&&au.includes(e.audit_example));
 check(scope,"one full qualified axiom command",au.match(/^#print axioms .+$/gm)?.join("\n")==="#print axioms "+e.fully_qualified_name);
 eq(scope,"literal audit applies every original argument in order",compact(ex.body),compact("by exact "+e.fully_qualified_name+" "+e.argument_names.join(" ")));
 for(const option of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])check(scope,"unchanged source/audit option "+option,s.includes(option)&&au.includes(option));
 check(scope,"no proof holes or added axioms",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(s)&&!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(au));
}
eq("generic","29 exact inputs",ge.argument_names,["e","u","E","L","p","selected","he","hu","hEL","heg","heu","hU0","hT0","hR0","hp0","hRoom","hOne","hPrevious","hLow","hThirteen","hUL","hUB","hTL","hTB","hRL","hRB","hBefore","hExit","hRun"]);
eq("actual","original 13 inputs",ae.argument_names,["t","d","L","hd","hL","hp","hcU","hcT","hcR","hcQ","hcS","hcZ","hpal"]);
eq("generic","sole accepted P13 import",gm.imports,["P196.Direct196Nongrowth.ElevenFiveFourMirroredThirteenAdvance"]);
const p13src=gf("context/ThirteenAdvance.lean.txt"),nextsrc=gf("context/MirroredNext.lean.txt");
const P=declarations(p13src),N=declarations(nextsrc);
pinned("generic","literal accepted P13 source",p13src,{bytes:30517,sha256:"24d60839c6896b33855dd2187c75b5d5a01d7e187ff9d4523f5bbca9d9e06d25",git_blob:"0f30c374a1d8664fc46a95a9c0b6745120cc8ad9"});
pinned("generic","literal accepted MirroredNext R1 source",nextsrc,{bytes:30715,sha256:"3ded7eee4fd5c81283ab9a10d9dfec8a47219ef06d415a725aca66ce96818f18",git_blob:"c3b01771ef0a47189a484f114bd6bc43ff78f507"});
const prov=JSON.parse(gf("LITERAL_HELPER_PROVENANCE.json"));
eq("generic","all twelve literal helper names",prov.map(x=>x.name),["back_equation","growth_identity","zero_cut_upper","zero_cut_nine_bit","one_cut_nine_bit","one_cut_lower","incoming_a_base","thirteen_seed_scalar","zero_after_one","zero_low_nine_scalar","physical_zero_low_nine_impossible","growth_equation"]);
const copyTable=[];
for(const q of prov){
 const src=q.source_module.endsWith(".ElevenFiveFourMirroredThirteenAdvance")?p13src:nextsrc;
 const origin=q.source_module.endsWith(".ElevenFiveFourMirroredThirteenAdvance")?P:N;
 pinned("generic","helper owner "+q.name,src,q.source);
 check("generic","whole literal helper "+q.name,G[q.name].private&&G[q.name].text===origin[q.name].text);
 pinned("generic","helper body pin "+q.name,G[q.name].text,q.body);
 check("generic","helper byte start "+q.name,src.indexOf(G[q.name].text.trimEnd())===q.source_start);
 copyTable.push({name:q.name,source:q.source,body:pin(G[q.name].text),literal:true});
}
const api=JSON.parse(gf("IMPORTED_API_BINDINGS.json")).public_lower_two;
eq("generic","accepted lower-two fifteen inputs",args(P[api.name].header,api.name),api.argument_names);
check("generic","public lower-two arity15",api.argument_count===15&&!P[api.name].private);
eq("generic","complete lower-two supplied type",bindersType(P[api.name]),api.complete_source_type);
const idx=JSON.parse(gf("context/ROOT_CURRENT_SUPPLIER_INDEX.json"));
const accepted=idx.records.find(x=>x.record_path==="accepted.five_four_mirrored_thirteen_advance2");
check("generic","existing P13 acceptance descriptor exact",accepted.status==="ACCEPTED_ORIGINAL_COMPILE_REPLAY_FULL_TYPE_AUDIT"&&same(accepted.source,pin(p13src))&&accepted.object.git_blob==="5800d1d99c33d962aa2af826879228a0b483c83d");
const newHelpers=declarations(gf("NewHelpers.lean.inc"));
eq("generic","sixteen bounded new helper declarations",Object.keys(newHelpers),["matched_balance","matched_aliases","physical_matched_incoming","thirteen_return_indices","strict_successor_order","strict_when_unequal","nine_precedes_exit","two_step_rank","two_or_four_room","grow_three_lower_two","grow_twelve_lower_two","grow_nine_lower_nine","grow_twelve_zero","grow_three_not_two","actual_thirteen_strict_seed","transfer_before_width"]);
for(const [n,d] of Object.entries(newHelpers))check("generic","new helper whole source "+n,d.text===G[n].text&&d.private);
check("generic","public proof construction exact",normalize(gf("PublicProof.lean.inc"))===GD.text);
const seed=G.ThirteenReturnSeed.body.trim(),four=G.ThirteenReturnFour.body.trim();
const expanded=G.PairedThirteenReturnProfile.body.trim().replace("ThirteenReturnSeed u L q","("+seed+")").replace("ThirteenReturnFour e u E L r","("+four+")");
const genericFull=ge.source_type.replace("PairedThirteenReturnProfile e u E L p selected",expanded);
eq("generic","independent full predicate expansion",compact(genericFull),compact(ge.full_expanded_type));
check("generic","no opaque new predicate in full audit",!/\b(ThirteenReturnSeed|ThirteenReturnFour|PairedThirteenReturnProfile)\b/.test(ge.full_expanded_type));

has("generic","matched balance uses actual growth and reflected recurrence",G.physical_matched_incoming.text,[
"(hPrevious : e (i-1)=d+9*carry e (E-(i-1)))",
"(hLow : carry e i=carry e (E-(i-1)))",
"(hValue : u i=d+c) (hC0 : 1≤c) (hC8 : c≤8)",
"have hBeta : beta≤1 := carry_bounded e E he.2.2.1",
"have hInner : inner≤1 := carry_bounded e E he.2.2.1",
"have hGrowth := growth_equation e E i he hi0 hiE heg",
"rw [heu i hiL,hValue,hPrevious,hLow] at hGrowth",
"have hBack := back_equation e E i he hiE",
"exact incoming_a_base (e i) beta inner (carry e (E-i)) (carry e (i+1)) c"
]);
const vars=["d","c","nextCarry","beta","value","back"];
const v=n=>vars.map(x=>x===n?1:0),add=(...xs)=>vars.map((_,i)=>xs.reduce((s,x)=>s+x[i],0)),mul=(k,x)=>x.map(y=>k*y),sub=(x,y)=>add(x,mul(-1,y));
const lhs=add(v("d"),v("c"),mul(10,add(v("nextCarry"),v("beta"))));
const rhs=add(v("value"),v("d"),mul(9,v("beta")),v("beta"),v("back"));
eq("generic","symbolic growth cancellation coefficients",sub(lhs,rhs),sub(add(v("c"),mul(10,v("nextCarry"))),add(v("value"),v("back"))));
has("generic","matched aliases preserve both actual carry cases",G.matched_aliases.text,[
"(hBack : back≤1)","(hValue : value=c+9*back) (hLow : low=back)",
"(value=c ∧ back=0 ∧ low=0) ∨","(value=c+9 ∧ back=1 ∧ low=1)",
"have hCases : back=0 ∨ back=1"
]);
has("generic","all three matched E balances use exact bases",GD.body,[
"physical_matched_incoming e u E L p 8 5 he heg heu",
"physical_matched_incoming e u E L q 5 3 he heg heu",
"physical_matched_incoming e u E L r 3 1 he heg heu"
]);
has("generic","only original room and width produce interior indices",G.thirteen_return_indices.text,[
"(hEL : L=E+1) (hRoom : p+2<E)",
"p<E ∧ p<L ∧ p+1<E ∧ p+1<L ∧ (p+1)+1<E ∧ (p+1)+1<L"
]);
has("generic","SAME p/q/r/s indices and no existential replacement",GD.body,[
"let q := p+1","let r := q+1","let s := r+1",
"have hqPrevious : q-1=p := Nat.add_sub_cancel p 1",
"have hrPrevious : r-1=q := Nat.add_sub_cancel q 1",
"have hsPrevious : s-1=r := Nat.add_sub_cancel r 1"
]);
check("generic","no induction or witness reselection in new physical proof",!/\b(induction|choose|Classical\.choose|obtain\s+⟨selected|obtain\s+⟨p,)\b/.test(GD.body));
has("generic","immediate selected equality is an explicit retained arm",GD.body,[
"have hQOrder : q≤selected := strict_successor_order p selected hBefore",
"by_cases hEqual : q=selected","have hAtExit : Q q=10 ∨ Q q=11 ∨ Q q=14",
"rw [hEqual]","exact hExit","exact Or.inl ⟨hEqual,hAtExit⟩"
]);
has("generic","future Q9 is derived only in the strict branch",GD.body,[
"have hQBefore : q<selected := strict_when_unequal q selected hQOrder hEqual",
"have hQQ : Q q=9 := hRun q (Nat.lt_succ_self p) hQBefore"
]);
check("generic","no added current or future Q premise",!/\(h[^:]*:\s*(?:Q\s+(?:p|q|r)|nextColumns[^)]*\s+r)/.test(GD.header)&&count(GD.header,"(hRun :")===1);
has("generic","strict seed consumes actual six cuts",G.actual_thirteen_strict_seed.text,[
"(hUL : carry u i=1) (hUB : carry u (L-i)=0)",
"(hTL : carry (nextColumns u L) i=0)",
"(hTB : carry (nextColumns u L) (L-i)=1)",
"(hRL : carry (nextColumns (nextColumns u L) L) i=1)",
"(hRB : carry (nextColumns (nextColumns u L) L) (L-i)=1)",
"have hUBq := back_equation u L i hu hi",
"have hTBq := back_equation T L i hTAdm hi",
"have hRBq := back_equation R L i hRAdm hi"
]);
has("generic","all three actual widths and admissible bounds",G.actual_thirteen_strict_seed.text,[
"have hTWidth : nextWidth u L=L",
"have hRWidth : nextWidth T L=L",
"NormalizationBridge.admissible_next u L hu",
"NormalizationBridge.admissible_next T L hTAdm",
"carry_bounded u L hu.2.2.1",
"carry_bounded T L hTAdm.2.2.1",
"carry_bounded R L hRAdm.2.2.1"
]);
has("generic","strict seed reuses scalar proof with original physical equations",G.actual_thirteen_strict_seed.text,[
"folded_emission_no_overflow u L i hi hu.2.2.2.1 hU0",
"folded_emission_no_overflow T L i hi hTAdm.2.2.2.1 hTNG",
"folded_emission_no_overflow R L i hi hRAdm.2.2.2.1 hRNG",
"rw [hTLow,Nat.add_zero] at hRF",
"have hSeed := thirteen_seed_scalar (u i) (T i) (R i) eta theta phi",
"hEta hTheta hPhi (hRAdm.2.2.1 i hi) hUBq hTBq hRBq hTF hRF hQF",
"exact ⟨hUI,hTI,hRI,hQQAt,hUBNext,hTBNext,hRBNext,hULNext,hTLNext,hRLNext⟩"
]);
has("generic","seed all four rows and all six outgoing carries",seed,[
"u q=8 ∧ T q=17 ∧ R q=14 ∧ Q q=9",
"carry u (L-(q+1))=0 ∧ carry T (L-(q+1))=0 ∧ carry R (L-(q+1))=0",
"carry u (q+1)=0",
"carry T (q+1)=1 ∧ carry R (q+1)=1"
]);
has("generic","all E5/14 and E3/12 aliases preserved",G.PairedThirteenReturnProfile.text,[
"(e p=5 ∧ carry e (E-p)=0 ∧ carry e q=0)",
"(e p=14 ∧ carry e (E-p)=1 ∧ carry e q=1)",
"(e q=3 ∧ carry e (E-q)=0 ∧ carry e r=0)",
"(e q=12 ∧ carry e (E-q)=1 ∧ carry e r=1)"
]);
has("generic","lower bound at r comes from the two actual E cases",GD.body,[
"have hEGrowthR := growth_identity e E r he heg hr0 hrE",
"rw [hrPrevious,heu r hrL] at hEGrowthR",
"have hAt : u r=output e r+3+carry e (E-r)",
"exact grow_three_lower_two",
"have hAt : u r+10=output e r+12+carry e (E-r)",
"exact grow_twelve_lower_two"
]);
has("generic","exact accepted lower-two call and complete result projections",GD.body,[
"physical_low_zero_one_one_lower_two\n      u L r hu hrL hU0 hT0 hR0 hULR hUBR hTLR hTBR hRLR hRBR hLowerR",
"obtain ⟨hRR,hQR,hTBS,hRBS,hULS,hRLS,hRCases⟩ := hRPoint",
"have hRValues : u r=2 ∨ u r=4"
]);
check("generic","single accepted public lower-two call",count(GD.body,"physical_low_zero_one_one_lower_two")===1);
has("generic","extra room uses only admissible reflection and u1=7",G.two_or_four_room.text,[
"(hu : Admissible L u) (hEL : L=E+1)",
"(hrE : r<E) (hOne : u 1=7) (hRows : u r=2 ∨ u r=4)",
"r+1<E := by",
"have hNotBoundary : r+1≠E",
"have hIndex : L-1-r=1 := by omega",
"have hMirror := hu.2.2.2.1 r hrL",
"rw [hIndex,hOne] at hMirror",
"rcases hRows with hTwo | hFour <;> omega"
]);
has("generic","new room supplied before U2 obstruction at s",GD.body,[
"have hsE : s<E := two_or_four_room u E L r hu hEL hrE hOne hRValues",
"have hsL : s<L := transfer_before_width E L s hEL hsE",
"have hEBackR := back_equation e E r he hrE"
]);
check("generic","room derivation precedes use at s",GD.body.indexOf("have hsE")<GD.body.indexOf("have hEGrowthS"));
has("generic","U2 with E3 contradiction is explicit",GD.body,[
"have hAt : 2=output e r+3+carry e (E-r)",
"False.elim (grow_three_not_two"
]);
has("generic","U2 with E12 yields actual E9 and reflected zero",GD.body,[
"have hAt : 2+10=output e r+12+carry e (E-r)",
"obtain ⟨hZeroSum,hEBR0⟩ := grow_twelve_zero",
"have hZeroDigit : 0=(e r+1)%10+(e r+carry e (E-s))/10",
"change 0=(e r+carry e r)%10+carry e (E-r) at hZeroSum",
"rw [hELR1,hEBackR] at hZeroSum",
"have hERNine := zero_after_one (e r) (carry e (E-s)) hZeroDigit"
]);
has("generic","U2 contradiction uses actual next cuts and derived lower9",GD.body,[
"have hEGrowthS := growth_identity e E s he heg hs0 hsE",
"rw [hsPrevious,heu s hsL,hERNine,hEBR0] at hEGrowthS",
"have hAtS : u s=output e s+9+carry e (E-s)",
"have hLowerS := grow_nine_lower_nine",
"physical_zero_low_nine_impossible\n            u L s hu hsL hU0 hULS hUBS0 hTBS hLowerS"
]);
has("generic","U4 result preserves all R/Q and next cut data",four,[
"u r=4 ∧ T r=9 ∧ R r=9 ∧ Q r=9",
"carry u (L-(r+1))=1 ∧ carry T (L-(r+1))=0 ∧ carry R (L-(r+1))=0",
"carry u (r+1)=0 ∧ carry T (r+1)=1 ∧ carry R (r+1)=1",
"(e r=1 ∧ carry e (E-r)=0 ∧ carry e (r+1)=0)",
"(e r=10 ∧ carry e (E-r)=1 ∧ carry e (r+1)=1)"
]);
has("generic","r strictness uses Q9 versus SAME selected cover",GD.body,[
"have hROrder : r≤selected := strict_successor_order q selected hQBefore",
"have hRBefore : r<selected := nine_precedes_exit Q r selected hROrder hQR hExit",
"have hRank : selected-r<selected-p := two_step_rank selected p hRBefore"
]);
has("generic","complete terminal return constructor",GD.body,[
"refine Or.inr ⟨hQBefore,hRBefore,hsE,hRank,hSeed,hMatchedQ.1,hMatchedQ.2,hQCases,?_⟩",
"exact ⟨hUR,hTR,hRR,hQR,hUBS,hTBS,hRBS,hULS,hTLS,hRLS,\n      hMatchedR.1,hMatchedR.2,hERCases⟩"
]);
const mathCertificates=[
 {name:"matched balance",hypotheses:"u_i=d+c; E_(i-1)=d+9 beta; low_i=beta; genuine growth equation",conclusion:"E_i+back_i=c+10 low_(i+1)",method:"Linear cancellation of d and ten beta; exact coefficient identity."},
 {name:"actual E aliases",hypotheses:"E_i<=18; actual low/reflected bits<=1; 1<=c<=8; both carry recurrences",conclusion:"E_i=c+9 back_i; low_(i+1)=back_i; both back0/back1 retained",method:"Literal accepted incoming_a_base plus the two actual bit cases."},
 {name:"extra physical room",hypotheses:"r<E; L=E+1; admissible reflection; u1=7; u_r in{2,4}",conclusion:"r+1<E",method:"The only excluded boundary r+1=E makes L-1-r=1, so reflection would give u_r=7."},
 {name:"U2 exclusion",hypotheses:"E_q=3 or12 with matching carries; actual lower-two ports",conclusion:"u_r=4",method:"E3 gives 2>=3 contradiction. E12 forces output_r=back_r=0, then E_r=9; at the now-interior s, growth gives U_s>=9, contradicting the literal zero-low/zero-back obstruction."},
 {name:"SAME selected progress",hypotheses:"q<selected; r=q+1; Q_r=9; Q_selected in{10,11,14}",conclusion:"r<selected and selected-r<selected-p",method:"Natural successor order gives r<=selected; equality contradicts the fixed exit cover; r=p+2 gives strict distance decrease."}
];
newFinding("generic","G01","The endpoint has exactly 29 inputs and one fully expanded audit; all actual row and carry hypotheses remain explicit.",{arguments:ge.argument_names});
newFinding("generic","G02","The sole module import is the accepted P13 supplier. Eleven P13 private declarations and one accepted MirroredNext growth declaration are byte-identical.",copyTable);
newFinding("generic","G03","Supplier acceptance descriptors are reused as existing authority; this source review grants no new binary verification or native credit.",{p13:accepted,qualification:idx.qualification});
newFinding("generic","G04","The three matched incoming steps use E bases 8->5, 5->3, and 3->1; each retains the actual 0/1 reflected carry.",{calls:[[8,5],[5,3],[3,1]],certificate:mathCertificates[0]});
newFinding("generic","G05","E_p=5/14 follows from actual growth and two actual carry recurrences, without an E-low-zero premise.",{certificate:mathCertificates[1]});
newFinding("generic","G06","The immediate q=selected arm retains all Q10/11/14 alternatives and does not assert Q_q=9.",{branch:"by_cases hEqual : q=selected"});
newFinding("generic","G07","Only q<selected invokes the existing Q9 prefix. Its six genuine carry cuts produce the full U8/T17/R14/Q9 seed and all six next cuts.",{seed});
newFinding("generic","G08","The seed scalar is the exact accepted private proof, not a new finite assignment search.",{helper:prov.find(x=>x.name==="thirteen_seed_scalar")});
newFinding("generic","G09","E_q=3/12 and matching low carry are retained. Both give the required actual U_r>=2.",{branches:["u_r=out+3+back","u_r+10=out+12+back"]});
newFinding("generic","G10","The accepted public lower-two theorem is applied once with its exact 15-input interface and actual 011/000 ports.",{type:api.complete_source_type,arguments:api.argument_names});
newFinding("generic","G11","The new r+1<E room is derived from original u1=7 and admissible reflection; it is not a new public premise.",mathCertificates[2]);
newFinding("generic","G12","U2/E3 is immediately impossible; U2/E12 forces E_r9 and an actual next-column lower9 contradiction after room is established.",mathCertificates[3]);
newFinding("generic","G13","The U4 return retains U4/T9/R9/Q9, every outgoing carry, and both E1/E10 matched aliases.",{four});
newFinding("generic","G14","Q_r=9 excludes r=the SAME selected exit and yields a strictly smaller selected-distance; no selected witness is replaced.",mathCertificates[4]);
newFinding("generic","G15","The complete audit is independently expanded from all three source predicates with no opaque new predicate remaining.",{audit_pin:pin(ga)});
newFinding("generic","G16","No A-history, future-Q premise, scalar census, or global orbit-occurrence conclusion is added.",{source_only:true});
newFinding("generic","G17","The original maxHeartbeats/maxRecDepth/async/autoImplicit settings remain exact; this review executes no Lean, checker, or original-provider process.",{native:0});

const delta=JSON.parse(af("CONCLUSION_DELTA.json")),ps=af("context/parent_source.lean.txt"),pa=af("context/parent_audit.lean.txt");
const PD=declarations(ps)[delta.original_public_name],pm=JSON.parse(af("context/parent_ENDPOINTS.json"));
eq("actual","literal generic packet embedded",af("context/generic_SOURCE_PACKET.json"),input.generic_packet_raw);
pinned("actual","whole reviewed de26 parent source",ps,parentReview.source);
pinned("actual","whole reviewed de26 parent full audit",pa,parentReview.audit);
eq("actual","old parent module exact",delta.oldmodule,parentReview.module);
eq("actual","old parent source pin exact",delta.parent_source,parentReview.source);
eq("actual","old parent audit pin exact",delta.parent_audit,parentReview.audit);
eq("actual","parent packet provenance exact",JSON.parse(af("context/parent_packet_pin.json")),parentReview.packet);
eq("actual","current two literal imports",am.imports,[parentReview.module,g.module]);
eq("actual","original complete thirteen binder names",args(AD.header,an),args(PD.header,PD.name));
const reconstructedHeader=once("actual","replace current public name",AD.header,an,delta.original_public_name);
const oldHeader=once("actual","remove only additive same-witness predicate",reconstructedHeader,delta.new_tail,delta.old_tail);
eq("actual","entire original public header inverse",oldHeader,PD.header);
eq("actual","same-witness source tail is additive only",delta.new_tail,delta.old_tail+" ∧ PairedThirteenActualProfile (columnSum e E) u E L (k+2*pairCount+1) selected");
check("actual","no added domain premise or witness replacement",delta.new_domain_premises===0&&delta.selected_rechosen===false&&delta.pairCount_rechosen===false&&delta.entire_parent_conclusion_retained===true);
eq("actual","full 13-source metadata relation",ae.source_type,bindersType(AD));
eq("actual","entire old source type retained by exact inverse",ae.source_type.replace(delta.new_tail,delta.old_tail),pm.endpoints[0].source_type);
eq("actual","all inherited open scopes retained",as.match(/^open .+$/gm).filter(x=>ps.includes(x)),ps.match(/^open .+$/gm));
eq("actual","all inherited full-audit open scopes retained",aa.match(/^open .+$/gm),pa.match(/^open .+$/gm));
eq("actual","new profile exact conditional contract",A.PairedThirteenActualProfile.text,normalize(delta.added_profile));
eq("actual","exact three local helper declarations",Object.values(A).filter(x=>x.private).map(x=>x.name),["original_prefix_one","paired_start_before","strict_terminal_thirteen_cuts"]);
for(const [n,d] of Object.entries(declarations(af("NewHelpers.lean.inc"))))eq("actual","local helper construction "+n,d.text,A[n].text);
const expectedProfile="def PairedThirteenActualProfile\n    (e u : Nat → Nat) (E L p selected : Nat) : Prop :=\n  p<selected → u p=13 → PairedThirteenReturnProfile e u E L p selected\n";
eq("actual","only strict U13 branch gains a return",A.PairedThirteenActualProfile.text,expectedProfile);
has("actual","original u1=7 extracted from the existing six-value prefix",A.original_prefix_one.text,[
"(hp : [u 0,u 1,u 2,u 3,u 4,u 5]=[1,7,15,11,6,14]) : u 1=7",
"have hTail := (List.cons.inj hp).2",
"exact (List.cons.inj hTail).1"
]);
const terminal=declarations(af("context/PairedTerminal.lean.txt"));
has("actual","existing terminal conjunction projection order",terminal.PairedTerminalProfile.text,[
"12≤u p ∧ u p≤14 ∧",
"MirroredSeventeenRows (u p) (T p) (R p) (Q p)",
"((p<selected ∧ MirroredStrictTerminalRows",
"(p=selected ∧ MirroredSelectedTerminalRows"
]);
has("actual","new strict helper retains equality branch as contradiction only under p<selected",A.strict_terminal_thirteen_cuts.text,[
"(hTerminal : PairedTerminalProfile u L p selected)",
"(hBefore : p<selected) (hThirteen : u p=13)",
"rcases hTerminal.2.2.2 with ⟨_hStrict,hRows⟩ | ⟨hEqual,_hRows⟩",
"rcases hRows with h12 | h13 | h14",
"(hThirteen.symm.trans hBad)",
"obtain ⟨_hU,_hT,_hR,_hQ,hUB,hTB,hRB,hUL,hTL,hRL⟩ := h13",
"exact ⟨hUL,hUB,hTL,hTB,hRL,hRB⟩",
"False.elim ((Nat.ne_of_lt hBefore) hEqual)"
]);
has("actual","strict U13 terminal row carries are exact",terminal.MirroredStrictTerminalRows.text,[
"x=13 ∧ t=6 ∧ r=14 ∧ q=9"
]);
const strictRows=compact(terminal.MirroredStrictTerminalRows.text);
check("actual","terminal actual strict U13 carries checked",strictRows.includes("x=13∧t=6∧r=14∧q=9∧eta=0∧theta=1∧phi=1∧ul=1∧tl=0∧rl=1"));
const selectedProof=af("SelectedProof.lean.inc");
eq("actual","exact parent proof prefix and new selected proof",":="+AD.body,delta.prefix_after+selectedProof);
check("actual","original parent proof prefix exact before substitution",ps.includes(delta.prefix_before));
const parentCallOld="ElevenSixFourteenQSixteenFiveNineSwappedRFiveFourAncestorFollowing.actual196_q_sixteen_five_nine_swapped_r_five_four_ancestor_following";
const parentCallNew="ElevenSixFourteenQSixteenFiveNineSwappedRFiveFourPairedTwelveSelected.actual196_q_sixteen_five_nine_swapped_r_five_four_paired_twelve_selected";
eq("actual","only parent call changes in retained proof prefix",delta.prefix_after.replace(parentCallNew,parentCallOld),delta.prefix_before);
has("actual","same complete parent witnesses returned",selectedProof,[
"obtain ⟨hStrict,pairCount,hStop,hTerminal,hRoom,hFirstAncestor,hTwelveSelected⟩",
"hOldSelected selected hSelectedExit",
"refine ⟨hStrict,pairCount,hStop,hTerminal,hRoom,hFirstAncestor,hTwelveSelected,?_⟩",
"let p := k+2*pairCount+1",
"have hRoomAt : p+2<E := hRoom",
"have hUOne : u 1=7 := original_prefix_one u hp"
]);
has("actual","previous matched E frame is the SAME pairCount frame",selectedProof,[
"have hPreviousIndex : p-1=k+2*pairCount :=\n    Nat.add_sub_cancel (k+2*pairCount) 1",
"have hFrame : MirroredPairFrame (columnSum e E) u E L (k+2*pairCount) := hStop.1",
"exact hFrame.1",
"exact hFrame.2.1"
]);
has("actual","strict cuts are derived from existing terminal profile",selectedProof,[
"have hTerminalAt : PairedTerminalProfile u L p selected := hTerminal",
"strict_terminal_thirteen_cuts u L p selected hTerminalAt hBeforeAt hThirteenAt"
]);
has("actual","exact 29-input generic application",selectedProof,[
"exact physical_paired_thirteen_return\n    (columnSum e E) u E L p selected heAdm hu hLE heg heu hcU hcT hcR\n    hp0 hRoomAt hUOne hPrevious hLow hThirteenAt\n    hUL hUB hTL hTB hRL hRB hBeforeAt hExit\n    (fun j hj hBeforeSelected =>\n      hNine j (Nat.le_trans hKP (Nat.le_of_lt hj)) hBeforeSelected)"
]);
check("actual","single physical call and unchanged selected certificate",count(selectedProof,"exact physical_paired_thirteen_return")===1&&count(selectedProof,"have hSelectedCopy := hSelectedExit")===1);
has("actual","full Q certificate projected without a strengthened assumption",selectedProof,[
"obtain ⟨_hSelectedLower,_hSelectedUpper,hExit,_hPrevQ,_hQLow,_hQBack,\n    _hSLow,_hSBack,_hZLow,_hZBack,hNine⟩ := hSelectedCopy",
"have hKP : k≤p := paired_start_before k pairCount"
]);
check("actual","no A-history or new scalar proof in the added selected body",!/\b(growth_equation|omega|incoming_a_base|thirteen_seed_scalar|Classical\.choose)\b/.test(selectedProof));
const expandedAt=expanded.replace(/\be\b/g,"(columnSum e E)").replace(/\bp\b/g,"thirteenStop");
const derivedActualExpansion="let thirteenStop := k+2*pairCount+1;\nthirteenStop<selected → u thirteenStop=13 →\n("+expandedAt+")";
eq("actual","independent full generic expansion under SAME stop",compact(delta.expanded_profile),compact(derivedActualExpansion));
check("actual","fresh expanded binder cannot capture original parent names",!pa.includes("thirteenStop")&&!ps.includes("thirteenStop"));
eq("actual","new expanded predicate is inside original pairCount witness",delta.new_full_audit_extension,delta.old_full_audit_extension.slice(0,-1)+" ∧ ("+delta.expanded_profile+"))");
let auditInverse=aa.replaceAll(a.module,delta.oldmodule).replaceAll(an,delta.original_public_name);
auditInverse=once("actual","full audit additive extension inverse",auditInverse,delta.new_full_audit_extension,delta.old_full_audit_extension);
eq("actual","complete 288594-byte original audit inverse",auditInverse,pa);
const auditForward=pa.replaceAll(delta.oldmodule,a.module).replaceAll(delta.original_public_name,an).replace(delta.old_full_audit_extension,delta.new_full_audit_extension);
eq("actual","complete 290461-byte current audit forward",auditForward,aa);
check("actual","expanded new audit has no opaque new return predicates",!/\b(PairedThirteenActualProfile|PairedThirteenReturnProfile|ThirteenReturnSeed|ThirteenReturnFour)\b/.test(ae.full_expanded_type));
eq("actual","metadata full expanded example and all 13 argument application",bindersType(aex),ae.full_expanded_type);
const balanced=s=>{const st=[],cl={")":"(","]":"[","}":"{"};for(const c of s){if("([{".includes(c))st.push(c);else if(")]}".includes(c)&&st.pop()!==cl[c])return false;}return st.length===0;};
check("generic","all source public-type delimiters balanced",balanced(ge.source_type)&&balanced(ge.full_expanded_type));
check("actual","entire current/parent public-type delimiters balanced",balanced(ae.source_type)&&balanced(ae.full_expanded_type)&&balanced(pm.endpoints[0].source_type));
newFinding("actual","A01","The new actual endpoint keeps all original 13 binders and every old conclusion; the complete public-header inverse is byte-exact.",{parent_source:pin(ps),new_source:pin(as)});
newFinding("actual","A02","The entire de26 parent, including FirstMirroredAncestorProfile and PairedTwelveSelectedProfile, is retained on the same selected and pairCount.",{old_tail:delta.old_tail,new_tail:delta.new_tail});
newFinding("actual","A03","Only the conclusion-side condition p<selected and U_p13 adds the new return. Original selected equality arms remain unchanged.",{profile:A.PairedThirteenActualProfile.text});
newFinding("actual","A04","The actual original prefix supplies u1=7 by two exact List.cons projections; no new public domain premise is introduced.",{helper:A.original_prefix_one.text});
newFinding("actual","A05","The six outgoing carry cuts are projected from the exact strict U13 terminal row; incompatible U12/U14 and selected-equality arms are excluded only under the existing guards.",{helper:A.strict_terminal_thirteen_cuts.text});
newFinding("actual","A06","The inherited p+2<E room is reused directly, and p-1=k+2*pairCount identifies the same matched E frame.",{selected_proof:pin(selectedProof)});
newFinding("actual","A07","The original Q9 prefix is transported from k to p using k<=p; the original selected exit cover is reused without a future Q premise.",{transport:"hNine j (Nat.le_trans hKP (Nat.le_of_lt hj)) hBeforeSelected"});
newFinding("actual","A08","The generic theorem is called once with exactly its 29 inputs; actual E is columnSum e E, and no A-history substitution is used.",{generic_endpoint:ge.fully_qualified_name});
newFinding("actual","A09","The new literal audit independently expands every new predicate under a fresh thirteenStop binder, inside the original pairCount scope.",{expanded_profile:delta.expanded_profile});
newFinding("actual","A10","The full 288594-byte parent audit is recovered by exact inverse, while the 290461-byte successor audit is independently reconstructed forward.",{old_audit:pin(pa),current_audit:pin(aa)});
newFinding("actual","A11","All inherited open scopes and all original 13 full audit arguments are preserved, including lets inside the complete public statement.",{argument_names:ae.argument_names});
newFinding("actual","A12","The existing de26 177+21 review is reused as a source authority, not relabeled as native admission. This new generic and actual pair remain source-only.",{parent_review:inputPins.parent_review});
newFinding("actual","A13","No source correction is required by this review; native correctness, runtime success, and final acceptance remain separate gates.",{native:0,provider_original:0,ref:0});
function makeReport(scope,p,s,au,m,d,e){
 const checks=all.filter(x=>x.scope===scope);
 return {schema:"p196-independent-paired-thirteen-"+scope+"-source-review-v1",status:"PASS_SOURCE_API_MATHEMATICS_STATIC_ONLY",reviewer:"verification_route",source_author:"support_witness_lean",packet:inputPins[scope+"_packet"],module:p.module,source:pin(s),audit:pin(au),full_endpoint_count:1,argument_counts:[e.argument_count],check_count:checks.length,checks,finding_count:findings[scope].length,findings:findings[scope],full_endpoint_table:[{name:e.name,fully_qualified_name:e.fully_qualified_name,argument_count:e.argument_count,argument_names:e.argument_names,complete_public_header:d.header,complete_literal_audit:au,complete_expanded_type:e.full_expanded_type}],complete_new_public_proof:d.body,source_correction_required:false,execution:{mode:"pure JavaScript source/API/manual mathematical review plus deterministic data checks",native_processes:0,provider_original_acquisitions:0,ref_mutations:0,acceptance_credit:0}};
}
const generic=makeReport("generic",g,gs,ga,gm,GD,ge);
generic.literal_private_reuse=copyTable;generic.mathematical_certificates=mathCertificates;generic.public_supplier={module:api.module,name:api.name,argument_names:api.argument_names,complete_source_type:api.complete_source_type,source:pin(p13src),acceptance_descriptor:accepted};generic.new_private_helpers=Object.values(newHelpers).map(d=>({name:d.name,header:d.header,pin:pin(d.text)}));
const actual=makeReport("actual",a,as,aa,am,AD,ae);
actual.retained_parent={module:parentReview.module,source:pin(ps),audit:pin(pa),review:inputPins.parent_review,checks:177,findings:21,whole_header_inverse:true,whole_audit_inverse:true,selected_rechosen:false,pairCount_rechosen:false,new_public_premises:0};
actual.generic_supplier={module:g.module,source:pin(gs),audit:pin(ga),status:"SOURCE_REVIEWED_NATIVE_NOT_CLAIMED"};
actual.new_private_helpers=Object.values(A).filter(x=>x.private).map(d=>({name:d.name,header:d.header,pin:pin(d.text)}));
return {schema:"p196-independent-paired-thirteen-combined-source-review-v1",status:"PASS_SOURCE_API_MATHEMATICS_STATIC_ONLY",reviewer:"verification_route",source_author:"support_witness_lean",inputs:inputPins,check_count:all.length,checks:all,shared_checks:all.filter(x=>x.scope==="shared"),finding_count:findings.generic.length+findings.actual.length,generic,actual,source_correction_required:false,qualification:"Independent complete source/API/manual mathematics review with reproducible byte, projection, inverse, and contract checks. No Lean compilation, object replay, provider-original acquisition, or new acceptance is claimed.",execution:{native_processes:0,provider_original_acquisitions:0,ref_mutations:0,source_changes:0}};
})
