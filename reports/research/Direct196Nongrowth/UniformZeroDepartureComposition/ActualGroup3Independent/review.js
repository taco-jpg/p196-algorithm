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

function signature(source,name,example=false){
 const marker=example?"example":"theorem "+name,re=new RegExp("^"+marker+"\\b","m"),m=re.exec(source);if(!m)throw Error("Missing declaration "+marker);
 const start=m.index,after=start+m[0].length,stack=[],close={")":"(","]":"[","}":"{"};let colon=-1,end=-1;
 for(let p=after;p<source.length;p++){const c=source[p];if(!stack.length&&source.slice(p,p+2)===":="){end=p;break;}if(!stack.length&&colon<0&&c===":")colon=p;if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==close[c])throw Error("Header delimiter "+marker+" at "+p);}
 if(colon<0||end<0)throw Error("Incomplete header "+marker);
 return{header:source.slice(start,end),binders:source.slice(after,colon),type:source.slice(after,end).trim(),result:source.slice(colon+1,end).trim()};
}
function strip(x){x=x.trim();while(x.startsWith("(")){let d=0,end=-1;for(let i=0;i<x.length;i++){if(x[i]==="(")d++;if(x[i]===")"&&--d===0){end=i;break;}}if(end!==x.length-1)break;x=x.slice(1,-1).trim();}return x;}
function split(x,op){x=strip(x);const stack=[],close={")":"(","]":"[","}":"{"};for(let p=0;p<x.length;p++){const c=x[p];if(!stack.length&&x.startsWith(op,p))return[x.slice(0,p).trim(),x.slice(p+op.length).trim()];if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==close[c])throw Error("Expression delimiter");}throw Error("Missing top-level "+op);}
function project(x,path){for(const i of path)x=split(x,"∧")[i-1];return strip(x);}
function parseLiteral(s,name){let p=s.indexOf(":=",s.indexOf("def "+name));p=s.indexOf("[",p);function ws(){while(p<s.length&&/\s/.test(s[p]))p++;}function read(){ws();const c=s[p];if(c==="["||c==="("){const e=c==="["?"]":")";p++;const a=[];ws();while(s[p]!==e){a.push(read());ws();if(s[p]===",")p++;else if(s[p]!==e)throw Error("Literal separator");ws();}p++;return a;}const m=/^\d+/.exec(s.slice(p));if(!m)throw Error("Nonliteral table");p+=m[0].length;return +m[0];}return read();}
function subst(s,map){return s.replace(/\b[A-Za-z_][A-Za-z0-9_']*\b/g,k=>Object.prototype.hasOwnProperty.call(map,k)?map[k]:k);}

const X={signature,strip,split,project,parseLiteral,subst};
const review=function(input){
 const checks=[];const check=(name,ok,evidence=null)=>{if(!ok)throw Error(name);checks.push({name,pass:true,evidence});};
 const eq=(name,a,b)=>check(name,a===b,typeof a==="string"&&a.length>500?{actual:U.pin(a),expected:U.pin(b)}:a);
 const compact=s=>s.replace(/\s+/g," ").trim();const count=(s,a)=>s.split(a).length-1;
 const split=(s,op)=>{try{return X.split(s,op)}catch{return [X.strip(s)]}};
 const chain=(s,op,limit=Infinity)=>{const out=[];let cur=X.strip(s);for(let step=0;step<limit;step++){cur=X.strip(cur);if(op==="∧"){if(/^(?:∃|∀)\s/.test(cur))break;let depth=0,lower=false;for(const ch of cur){if("([{".includes(ch))depth++;else if(")]}".includes(ch))depth--;else if(depth===0&&(ch==="→"||ch==="∨"))lower=true;}if(lower)break;}let p;try{p=X.split(cur,op)}catch{break;}out.push(p[0]);cur=p[1];}out.push(cur);return out;};
 const exists=s=>{s=X.strip(s);check("Existential node is explicit",s.startsWith("∃ "));let depth=0;for(let k=0;k<s.length;k++){if("([{".includes(s[k]))depth++;if(")]}".includes(s[k]))depth--;if(s[k]===","&&depth===0)return {binders:s.slice(1,k).trim(),body:s.slice(k+1).trim()};}throw Error("Missing existential delimiter");};
 const pin=(name,raw,p)=>{const q=U.pin(raw);for(const k of ["bytes","sha256","git_blob"])if(p[k]!==undefined)eq(name+" "+k,q[k],p[k]);return q;};
 const P=JSON.parse(input.packet),A=JSON.parse(input.author_input),b=A.build_input,o=A.expected_outputs;
 const R=JSON.parse(input.frontier_independent_report),RR=JSON.parse(input.frontier_independent_reproduction);
 pin("Frozen packet",input.packet,{git_blob:"e2e51430fef6c69fecb22e4dda5d8fabfc04209c"});
 pin("Complete genuine author input",input.author_input,{git_blob:"74a1edbbfe3f59a795f743dad8f9a7d4816994cd"});
 pin("Frozen author reproduction",input.author_reproduction,{git_blob:"6b54e422b58679f76135b7093f5a9e3750ee1786"});
 pin("Independent full34 report",input.frontier_independent_report,{bytes:95127,sha256:"518c0b8ca43998871569b79b68097c1d2827a68d4552e02fd95912fea1b3c8fa",git_blob:"7aa967637d2c5e52e2bed8592c91e4b0d0fe7844"});
 pin("Independent full34 reproduction",input.frontier_independent_reproduction,{git_blob:"7acc7399cc604eed33e9e46698f78a33008c3a93"});
 eq("Reused full34 passed",R.passed,399);eq("Reused full34 findings",R.findings.length,20);
 for(const [k,raw]of Object.entries(o))pin("Current "+k,raw,A.expected_pins[k]);
 for(const [k,raw]of Object.entries(A.context))pin("Context "+k,raw,A.context_pins[k]);
 const pr=JSON.parse(A.context.parent_review),cr=JSON.parse(A.context.common_review);
 eq("Reused parent935",pr.passed,935);eq("Reused parent24 findings",pr.findings.length,24);
 eq("Reused common25 checks",cr.check_count,96);eq("Reused common25 findings",cr.finding_count,17);
 eq("Common25 review limits unused44",cr.limitations.full44_reviewed,false);
 eq("Frozen author's older frontier status preserved",P.source_authority.frontier.status,"Root-authored SOURCE_ONLY; no independent or native acceptance asserted");
 eq("Frozen author's review pending retained",P.author.independent_review_pending,true);
 eq("Current source native status preserved",P.status,"SOURCE_ONLY_UNCOMPILED");
 const built=new Function(A.builder)()(b);
 for(const [k,raw]of Object.entries(o))eq("Complete source construction "+k,built[k],raw);
 pin("Whole parent source",b.parent_source,P.source_authority.parent.source);pin("Whole parent audit",b.parent_audit,P.source_authority.parent.audit);
 pin("Current common source",b.common_current_source,P.source_authority.common_current.source);
 pin("Original common source",b.common_initial_source,P.source_authority.common_initial.source);
 pin("Current full34 source",b.frontier_source,R.source);pin("Current full34 audit",A.context.frontier_audit,R.audit);
 pin("Private edge transport",b.canonical_edge_helper,P.source_authority.edge_helper.pin);
 const name="actual196_older_third_group3_forward_necessity",mod=P.module,full=mod+"."+name;
 const single=(src,n)=>{const re=new RegExp("^(?:private )?theorem "+n+"\\b","m"),hit=re.exec(src);if(!hit)throw Error("Missing theorem "+n);const tail=src.slice(hit.index),next=/\n(?:private )?(?:theorem|def|abbrev|end)\b/.exec(tail);return {text:(next?tail.slice(0,next.index):tail).trim()};};
 const ds=U.declarations(o.source),dp=U.declarations(b.parent_source),cs={physical_fifteen_forward_necessity:single(b.common_current_source,"physical_fifteen_forward_necessity")},ci={physical_fifteen_forward_necessity:single(b.common_initial_source,"physical_fifteen_forward_necessity")};
 const s=X.signature(o.source,name),a=X.signature(o.audit,"example",true),p=X.signature(b.parent_source,"actual196_older_third_column_seven"),pa=X.signature(b.parent_audit,"example",true);
 const f=X.signature(b.frontier_source,"residual_third_forward_seventh_frontier"),c=X.signature(b.common_current_source,"physical_fifteen_forward_necessity");
 const args=U.args(s.header,name),oldArgs=U.args(p.header,"actual196_older_third_column_seven");
 eq("Exactly one actual endpoint",Object.values(ds).filter(q=>!q.private).length,1);eq("Original24 arity",args.length,24);
 eq("All original binders whole-byte exact",s.binders,p.binders);eq("All original literal binders exact",a.binders,pa.binders);
 args.forEach((n,j)=>eq("Original argument "+j,n,oldArgs[j]));
 const sp=split(s.result,"∧"),ap=split(a.result,"∧"),oldTail=split(p.result,"∧").at(-1),oldAuditTail=split(pa.result,"∧").at(-1);
 eq("Current top-level source conjunction count",sp.length,2);eq("Current literal top-level conjunction count",ap.length,2);
 eq("Whole source parent first conjunct",X.strip(sp[0]),X.strip(p.result));eq("Whole literal parent first conjunct",X.strip(ap[0]),X.strip(pa.result));
 const delta=JSON.parse(o.delta),extra=delta.added_same_witness_conjunct;
 eq("Exactly one appended source leaf",count(sp[1],extra),1);eq("Exactly one appended literal leaf",count(ap[1],extra),1);
 eq("Exact source tail inverse",sp[1].replace(extra,""),oldTail);
 eq("Exact literal tail inverse",ap[1].replace(extra,""),oldAuditTail);
 eq("Author whole source parent record",delta.source_whole_parent,p.result);eq("Author whole literal parent record",delta.audit_whole_parent,pa.result);
 eq("No new premise declared",delta.new_public_premises,0);
 const cm={m:"(columnSum m N)",k:"(columnSum k K)",j:"(columnSum j J)",c:"(columnSum c C)"};
 const fm={x:"(columnSum x T)",w:"(columnSum w Q)",v:"(columnSum v R)",s:"(columnSum s P)",m:"(columnSum m N)",k:"(columnSum k K)",P:"T",Q:"Q"};
 const expectedExtra=" ∧\n                  (wordPrefix (columnSum w Q) 6 = [1,6,8,5,6,14] →\n                    columnSum f U 5 = 15 →\n                    ("+X.subst(c.result,cm)+") ∧\n                    ("+X.subst(f.result,fm)+"))";
 eq("Independent full25/full34 substitution",extra,expectedExtra);
 eq("Whole common25 body unchanged",cs.physical_fifteen_forward_necessity.text.trim(),ci.physical_fifteen_forward_necessity.text.trim());
 eq("Common25 public domain count",U.args(c.header,"physical_fifteen_forward_necessity").length,25);
 eq("Frontier34 public domain count",U.args(f.header,"residual_third_forward_seventh_frontier").length,34);
 eq("Full34 report binds entire type",R.complete_public_header,f.header);
 for(const n of ["fourth_quadruple","fourth_x_last"])eq("Literal parent helper "+n,ds[n].text,dp[n].text);
 eq("Exact factored canonical transport",ds.same_canonical_next_columns.text.trim(),b.canonical_edge_helper.trim());
 const proof=ds[name].body,has=(n,t)=>check(n,proof.includes(t));
 has("Exact original24 call","t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent");
 has("Whole parent proof retained","refine ⟨hCurrent, ?_⟩");
 has("All old guards introduced in order","intro hr6 hD5 hThird");
 has("New F5 guard is conclusion-side","intro hGroup hF15");
 const cPath=[1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,2,2,2,2,1];
 eq("Actual C-zero projection",X.project(p.result,cPath),"carry (columnSum c C) C = 0");
 has("Proof uses exact C-zero path","hCurrent."+cPath.join("."));
 const q=chain(oldTail,"→",3);eq("Old outer guard count",q.length,4);
 ["r = 6","columnSum d L 5 = 14","wordPrefix (columnSum c C) 5 = [4,14,2,16,8]"].forEach((x,j)=>eq("Conclusion guard "+j,compact(q[j]),x));
 const z=chain(q[3],"∧");eq("Retained A5",compact(z[0]),"columnSum a V 5 = 14");eq("Retained E5",compact(z[1]),"columnSum e W 5 = 9");
 const jk=exists(z.slice(2).join(" ∧ "));eq("SAME J/K witnesses",jk.binders,"(j k : Nat → Nat) (J K : Nat)");
 const jt=chain(jk.body,"∧"),rows=chain(jt[0],"∧");
 const rowExpected=["Canonical (orbit 196 (t-6)) j J","Canonical (orbit 196 (t-7)) k K","J = C","K = J","wordPrefix (columnSum j J) 5 = [2,7,1,8,4]","wordPrefix (columnSum k K) 5 = [1,3,10,13,11]","carry (columnSum j J) J = 0","carry (columnSum k K) K = 0","columnSum k K 5 = 12","carry (columnSum k K) 6 = 1","carry (columnSum j J) 6 = 0","carry (columnSum c C) 6 = 1","carry (columnSum b B) 6 = 0","backCarry (columnSum j J) J 6 = 1"];
 eq("hRows field count",rows.length,15);rowExpected.forEach((v,j)=>eq("hRows field "+j,compact(rows[j]),v));
 const fcases=split(rows[14],"∨");eq("Both F5 alternatives retained",fcases.length,2);
 const f6=chain(fcases[0],"∧"),f15=chain(fcases[1],"∧");eq("Six alternative is actual F5",compact(f6[0]),"columnSum f U 5 = 6");eq("Fifteen alternative is actual F5",compact(f15[0]),"columnSum f U 5 = 15");
 eq("Derived K-back6 from SAME F15",compact(f15[4]),"backCarry (columnSum k K) K 6 = 1");eq("Derived C-back6 from SAME F15",compact(f15[5]),"backCarry (columnSum c C) C 6 = 1");
 const me=exists(jt.slice(1).join(" ∧ "));eq("SAME M witness",me.binders,"(m : Nat → Nat) (N : Nat)");
 const mt=chain(me.body,"∧"),mr=chain(mt[0],"∧");
 eq("hM field count",mr.length,12);
 ["Canonical (orbit 196 (t-8)) m N","K = N+1","L = N+4","13 ≤ N","17 ≤ L","wordPrefix (columnSum m N) 5 ∈ OldestFiveIncomingFork.forkSources","carry (columnSum m N) N = 1"].forEach((v,j)=>eq("hM field "+j,compact(mr[j]),v));
 eq("Actual M-to-K map",compact(mr[7]),"(∀ i, i < K → nextColumns (columnSum m N) N i = columnSum k K i)");
 const mc=split(mr[11],"∨");eq("Both M5 cases retained",mc.length,2);eq("M15 supplies actual lower6",compact(chain(mc[1],"∧")[1]),"carry (columnSum m N) 6 = 1");
 has("F6 rejected only under supplied F15","(hSix.1.symm.trans hF15)");has("M6 rejected only under derived M15","(hSix.1.symm.trans hM5)");
 const se=exists(mt.slice(5).join(" ∧ "));eq("SAME S witness",se.binders,"(s : Nat → Nat) (P : Nat)");
 const st=chain(se.body,"∧"),sr=st[0],ve=exists(st.slice(1).join(" ∧ ")),vt=chain(ve.body,"∧"),vr=vt[0],we=exists(vt.slice(1).join(" ∧ ")),wt=chain(we.body,"∧"),wr=wt[0];
 eq("SAME V witness",ve.binders,"(v : Nat → Nat) (R : Nat)");eq("SAME W witness",we.binders,"(w : Nat → Nat) (Q : Nat)");
 const proj=(label,expr,path,expected)=>eq(label,compact(X.strip(X.project(expr,path))),compact(X.strip(expected)));
 proj("S canonical",sr,[1,1],"Canonical (orbit 196 (t-9)) s P");
 proj("S pointwise edge",sr,[1,2,2,1],"(∀ i, i < N → nextColumns (columnSum s P) P i = columnSum m N i)");
 const sg=split(X.project(sr,[2,2]),"∨");eq("S growing branch conflicts at M1",compact(chain(sg[0],"∧")[0]),"columnSum m N 1 = 2");
 eq("S nongrowth clock",compact(chain(sg[1],"∧")[1]),"carry (columnSum s P) P = 0");eq("S nongrowth width",compact(chain(sg[1],"∧")[2]),"P = N");
 proj("V canonical",vr,[1],"Canonical (orbit 196 (t-10)) v R");
 proj("V pointwise edge",vr,[2,2,2,1],"(∀ i, i < P → nextColumns (columnSum v R) R i = columnSum s P i)");
 const vg=split(X.project(vr,[2,2,2,2,2,2]),"∨");eq("V growing branch conflicts at M1",compact(chain(vg[0],"∧")[0]),"columnSum m N 1 = 2");
 eq("V nongrowth clock",compact(chain(vg[1],"∧")[1]),"carry (columnSum v R) R = 0");
 proj("W canonical",wr,[1],"Canonical (orbit 196 (t-11)) w Q");proj("W width",wr,[2,1],"Q = R");
 proj("W pointwise edge",wr,[2,2,1],"(∀ i, i < R → nextColumns (columnSum w Q) Q i = columnSum v R i)");
 proj("W actual nongrowth",wr,[2,2,2,1],"carry (columnSum w Q) Q = 0");
 const xt=split(wt[1],"→");eq("Actual M1 condition retained",compact(xt[0]),"columnSum m N 1 = 11");
 const xe=exists(xt[1]);eq("SAME X witness",xe.binders,"(x : Nat → Nat) (T : Nat)");
 const xr=chain(xe.body,"∧");
 const xp=[[0,"Canonical (orbit 196 (t-12)) x T"],[1,"12 ≤ T"],[2,"(∀ i, i < Q → nextColumns (columnSum x T) T i = columnSum w Q i)"],[7,"carry (columnSum x T) T = 1"],[8,"Q = T+1"],[10,"N = T+1"],[11,"L = T+5"]];
 xp.forEach(([j,v])=>eq("X retained field "+j,compact(xr[j]),v));
 eq("Whole uniform group3 result retained",xr.at(-1),X.strip(b.old_uniform_extra.replace(/^\s*∧\s*/,"")));
 for(const suffix of ["hMNot0, hMNot1, hMNot2, hCorner, s, P, hSRecord, v, R, hVRecord,\n    w, Q, hWRecord","hQT, hClocks, hNT, hLT, hForbidden, hSurvives, hUniform"])has("SAME tuple reconstruction "+suffix.slice(0,20),suffix);
 const foundation=A.context.foundation,prefix=A.context.prefix_source;
 const rs=X.signature(foundation,"representation_next"),ag=X.signature(prefix,"canonical_columns_agree"),wb=X.signature(foundation,"numeric196_width_bounds");
 check("Representation API exact width and output direction",rs.result.includes("Canonical (Lychrel196.step n) e (nextWidth q L)")&&rs.result.includes("columnSum e (nextWidth q L) i = nextColumns q L i"));
 eq("Canonical agreement width and columns",compact(ag.result),"L = W ∧ ∀ i, i < L → columnSum d L i = columnSum e W i");
 check("Accepted actual196 upper width inequality",wb.result.includes("2*W ≤ K+7"));
 eq("Factored transport header count",U.args(ds.same_canonical_next_columns.header,"same_canonical_next_columns").length,7);
 check("Factored map target-domain bound",ds.same_canonical_next_columns.header.includes("∀ i, i<W →"));
 check("Factored map uses same canonical step",ds.same_canonical_next_columns.body.includes("(step n) y e (nextWidth (columnSum d L) L) W hy he"));
 check("Representation orientation explicit",ds.same_canonical_next_columns.body.includes("(hrep i (by omega)).symm.trans (hcols i (by omega))"));
 const algebra={JminusNminus1:[[1,"K-N-1"],[-1,"K-J"]],CminusNminus1:[[1,"K-N-1"],[-1,"K-J"],[-1,"J-C"]],NminusQ:[[1,"N-T-1"],[-1,"Q-T-1"]],time:"t-27 >= 2*(N-13), from L=N+4 and 2*L<=t+7"};
 eq("Time certificate constant",2*13+8-7,27);
 for(const s of ["have hJN : J = N+1 := by omega","have hCN : C = N+1 := by omega","have ht27 : 27 ≤ t := by omega","have hNQ : N = Q := by omega","have hRQ : R = Q := hWRecord.2.1.symm"])has("Exact width/time deduction "+s,s);
 for(const [p0,p1,w0,w1]of [[7,6,"k K","j J"],[6,5,"j J","c C"]]){
 has("Canonical time join "+p0+"->"+p1,"rw [show t-"+p0+"+1 = t-"+p1+" by omega] at hAt");
 has("Qualified accepted orbit_add "+p0,"LychrelCertificates.orbit_add 196 (t-"+p0+") 1");
 check("Time subtraction safe "+p0,27>=p0);
 }
 const commonCall="(columnSum m N) (columnSum k K) (columnSum j J) (columnSum c C) N\n    hmAdm hkN hjN hcN (by omega) hMGrow hKZeroN hJZeroN hCZeroN\n    hMK6 hKJ6 hJC6 hM5 hMLow hKLow hJLow hCLow\n    hKBackN hJBackN hCBackN";
 has("Exact25 ordered application",commonCall);
 const commonArgs=["m","k","j","c","N","hm","hk","hj","hc","hRoom","hMGrow","hKZero","hJZero","hCZero","hMK","hKJ","hJC","hM5","hMLow","hKLow","hJLow","hCLow","hKBack","hJBack","hCBack"];
 U.args(c.header,"physical_fifteen_forward_necessity").forEach((n,j)=>eq("Full25 argument order "+j,n,commonArgs[j]));
 proj("Common next-back K7",c.result,[2,2,2,2,1],"backCarry k (N+1) 7=0");
 const choice=X.project(c.result,[2,2,2,2,2,2,2]);eq("Complete common M choice",compact(X.strip(choice)),compact(X.strip("((m 6=8 ∧ backCarry m N 6=0 ∧ carry m 7=0) ∨ (m 6=17 ∧ backCarry m N 6=1 ∧ carry m 7=1))")));
 const frontierCall="(columnSum x T) (columnSum w Q) (columnSum v R)\n      (columnSum s P) (columnSum m N) T Q\n      hxAdm hwAdm hvAdmQ hsAdmQ (by omega) hQT\n      hXGrow hWRecord.2.2.2.1 hvZeroQ hsZeroQ\n      (fun i hi => hXW i (by omega)) hWV hVS hSM\n      hGroup hVPrefix hSPrefix hM5 hLast\n      (columnSum k K) hmQ hkQ hMGrowQ hMK7Q hMLow hMChoice hKBack7Q";
 has("Exact34 ordered application",frontierCall);has("Both complete supplier results returned","exact ⟨hForward, hSeventh⟩");
 for(const [n,width]of [["m","N"],["k","K"],["j","J"],["c","C"],["x","T"],["w","Q"],["v","R"],["s","P"]])has("Actual admissibility "+n,") "+n+" "+width+" ");
 for(const line of ["simpa only [hKN] using hkAdm","simpa only [hJN] using hjAdm","simpa only [hCN] using hcAdm","simpa only [hRQ] using hvAdm","simpa only [hPQ] using hsAdm","simpa only [hNQ] using hmAdm","simpa only [hNQ] using hkN","simpa only [hNQ] using hForward.2.2.2.2.1"])has("Exact width normalization "+line,line);
 const ep=JSON.parse(o.endpoints).endpoints[0];
 eq("Metadata source whole header",ep.complete_public_header,s.header);eq("Metadata literal whole header",ep.complete_literal_audit,a.header);eq("Metadata arity",ep.argument_count,24);
 for(const cmd of ["#check @"+full,"#print "+full,"#print axioms "+full])check("Audit command "+cmd,o.audit.includes(cmd));
 check("Literal audit exact24 application",o.audit.endsWith("    "+args.join(" ")+"\n"));
 for(const option of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"]){check("Source option "+option,o.source.includes("set_option "+option));check("Audit option "+option,o.audit.includes("set_option "+option));}
 check("Source DecimalZeroGap scope",o.source.includes("open DecimalDigits FoldedDecimal DecimalZeroGap"));
 check("Audit DecimalZeroGap scope",o.audit.includes("DecimalZeroGap"));
 check("No new opaque predicate definitions",!/\b(?:def|abbrev)\b/.test(o.source.slice(o.source.indexOf("namespace "))));
 check("No proof admissions/native tactics",!/\b(?:sorry|admit|axiom|native_decide|run_tac)\b/.test(o.source));
 check("No bare unsupported by_contra",!/\bby_contra\b/.test(o.source));
 eq("No full44 theorem call",count(proof,"physical_fifteen_forward_necessity"),1);
 const findings=[
 "This independent review covers only the current full24 actual adapter and exact supplier applications.",
 "All24 caller binders are byte-identical to the established parent; no new public carry, clock, width or prefix premise appears.",
 "The complete parent source result and complete expanded parent audit remain the first conjunct.",
 "Deleting the single added SAME-witness leaf recovers both old final records exactly.",
 "The old935+24 parent review, common25 96+17 review and full34 399+20 review are reused without reexecuting those proof suites.",
 "Frozen author labels remain unmodified; the later full34 peer result is bound separately by exact source, audit and whole report.",
 "The new guard is conclusion-side group3 W-prefix and actual F5=15; the original F5=6 alternative remains in the whole parent.",
 "The SAME actual J/K/M/S/V/W/X witnesses are unpacked and repackaged; no canonical witness is reselected.",
 "Actual M5=15 is derived from the retained group3 prefix; its lower-six carry is obtained from the retained matched M case.",
 "Actual K/C backward-six ones are selected only from the retained F5=15 arm, while J backward-six is already present.",
 "The C nongrowth projection is checked against the complete parsed parent type.",
 "Canonical representation-next and canonical column agreement have the correct width and equality directions.",
 "The t>=27 deduction follows from N>=13, L=N+4 and the accepted 2L<=t+7 width bound; both t-7 and t-6 joins are safe.",
 "The common25 call binds actual M/K/J/C maps at column6 and all13 arithmetic/clock premises in their declared order.",
 "Only the reviewed common25 declaration is used; the separate current full44 endpoint is outside this review.",
 "Width rewrites use SAME N,Q,P,R,T records and preserve every actual columnSum function.",
 "The full34 application uses the derived M6=8/17 alternatives and K-back7=0, with the original26 premises unchanged.",
 "Both M6 branches and all three M17 seventh-column alternatives remain in the complete literal conclusion.",
 "The imported audit contains the whole expanded inherited result plus literal common25 and full34 conclusions and all24 arguments.",
 "Source construction reproduced all five complete author outputs exactly; no source correction was required.",
 "This is source/API/mathematics review only, not Lean elaboration, native acceptance or an actual-orbit realizability claim.",
 "No host, native, provider-original, activation or ref operation occurred; fixed15 scope is unchanged."
 ];
 return {schema:"p196-independent-actual-group3-forward-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",reviewer:"verification_route",passed:checks.length,findings,checks,packet:U.pin(input.packet),module:mod,endpoint:name,arguments:args,source:U.pin(o.source),audit:U.pin(o.audit),complete_public_header:s.header,complete_literal_audit:a.header,retention:{parent_source:U.pin(b.parent_source),parent_audit:U.pin(b.parent_audit),source_parent_inverse:true,audit_parent_inverse:true,same_witnesses:["j","k","m","s","v","w","x"],no_new_public_premise:true},suppliers:{parent:{report:U.pin(A.context.parent_review),passed:935,findings:24,reexecuted:false},common25:{report:U.pin(A.context.common_review),passed:96,findings:17,reexecuted:false,unused44_reviewed:false},full34:{report:U.pin(input.frontier_independent_report),passed:399,findings:20,reexecuted:false,source:R.source,audit:R.audit,reproduction:U.pin(input.frontier_independent_reproduction)}},algebra,author_reconstruction:{outputs:Object.fromEntries(Object.entries(o).map(([k,v])=>[k,U.pin(v)])),whole_exact:true,author_suite_reexecuted:false},qualification:{source_only:true,uncompiled:true,native:0,host:0,provider_original:0,refs:0,activation:0,actual196_realization:false,fixed15_unchanged:true,frozen_author_peer_pending_preserved:true}};
};
return review(input);
