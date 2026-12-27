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

function reviewActualCenteredShape(I){
  const checks=[], findings=[];
  const json=x=>JSON.stringify(x,null,2)+"\n";
  const norm=x=>x.replace(/\s+/g,"");
  function check(name,pass,evidence=null){if(!pass)throw Error(name);checks.push({name,pass:true,evidence});}
  function equal(name,a,b){check(name,a===b,{actual:typeof a==="string"&&a.length>350?U.pin(a):a,expected:typeof b==="string"&&b.length>350?U.pin(b):b});}
  function same(name,a,b){equal(name,norm(X.strip(a)),norm(X.strip(b)));}
  function contains(name,s,t){check(name,s.includes(t),t.length<300?t:U.pin(t));}
  function one(s,a,b,name){check(name+" occurrence",s.split(a).length===2,U.pin(a));return s.replace(a,b);}
  function mul(a,b){return a.reduce((s,v,k)=>s+v*b[k],0);}
  function words(s){const out=[];let start=-1,st=[];const C={")":"(","]":"[","}":"{"};for(let p=0;p<=s.length;p++){let c=s[p]||" ";if(start<0&&!/\s/.test(c))start=p;if("([{".includes(c))st.push(c);else if(")]}".includes(c)&&st.pop()!==C[c])throw Error("Argument delimiter");if(/\s/.test(c)&&!st.length&&start>=0){out.push(s.slice(start,p));start=-1;}}if(st.length)throw Error("Argument unclosed");return out;}
  function ex(s){s=X.strip(s);if(!s.startsWith("∃ "))throw Error("Expected existential");let st=[],C={")":"(","]":"[","}":"{"};for(let p=2;p<s.length;p++){const c=s[p];if(!st.length&&c===",")return {binders:s.slice(2,p).trim(),body:s.slice(p+1).trim()};if("([{".includes(c))st.push(c);else if(")]}".includes(c)&&st.pop()!==C[c])throw Error("Existential delimiter");}throw Error("Existential end");}
  function chain(s){const out=[];for(;;){const term=X.strip(s);if(/^(?:∀|∃)\s/.test(term)){out.push(term);return out;}let p;try{p=X.split(term,"∧");}catch(e){if(!String(e.message).startsWith("Missing top-level"))throw e;out.push(term);return out;}let arrow=null;try{arrow=X.split(term,"→");}catch(e){if(!String(e.message).startsWith("Missing top-level"))throw e;}if(arrow&&arrow[0].length<p[0].length){out.push(term);return out;}out.push(X.strip(p[0]));s=p[1];}}
  function theoremBlock(src,name){const re=new RegExp("^(?:private )?theorem "+name+"\\b","m"),m=re.exec(src);if(!m)throw Error("Theorem "+name);const tail=src.slice(m.index),next=/\n(?:private theorem|theorem|def|abbrev|structure|namespace|end|#print)\b/.exec(tail);return tail.slice(0,next?next.index:tail.length).trimEnd();}
  function binders(header,name){const sig=header.slice(header.indexOf(name)+name.length),out=[];let p=0;while(p<sig.length){while(/\s/.test(sig[p]||""))p++;if(!"({[".includes(sig[p]||"\0"))break;const start=p,st=[],C={")":"(","]":"[","}":"{"};do{const c=sig[p++];if("([{".includes(c))st.push(c);else if(")]}".includes(c)&&st.pop()!==C[c])throw Error("Binder");}while(st.length&&p<sig.length);const inner=sig.slice(start+1,p-1),ix=inner.indexOf(":");for(const n of inner.slice(0,ix).trim().split(/\s+/))out.push({name:n,type:inner.slice(ix+1).trim()});}return out;}


 function pin(n,raw,p){const z=U.pin(raw);check(n,["bytes","sha256","git_blob"].every(k=>z[k]===p[k]),z);}
 function decl(raw,name){const m=new RegExp("^(?:private )?(?:theorem|def) "+name+"\\b","m").exec(raw);if(!m)throw Error(name);const t=raw.slice(m.index),n=/\n(?:private )?(?:theorem|def|end|#print)\b/.exec(t);return t.slice(0,n?n.index:t.length).trimEnd();}
 function arrow(s,a,label){const z=X.split(s,"→");same(label,z[0],a);return z[1];}
 function exists(s){const e=ex(s);return{...e,names:e.binders.startsWith("(")?binders("theorem fake "+e.binders,"fake").map(x=>x.name):e.binders.split(/\s+/)};}
 function unpack(s,names,label){const map={},events=[];let pending=[];for(let i=0;i<names.length;i++){const n=names[i];if(pending.length){const v=pending.shift();map[n]="EXISTENTIAL "+v;events.push({binding:n,existing_variable:v});continue;}s=X.strip(s);if(s.startsWith("∃")){const e=exists(s);pending=e.names;s=e.body;const v=pending.shift();map[n]="EXISTENTIAL "+v;events.push({binding:n,existing_variable:v});continue;}if(i===names.length-1){map[n]=s;events.push({binding:n,type:s});break;}const z=X.split(s,"∧");map[n]=X.strip(z[0]);events.push({binding:n,type:map[n]});s=z[1];}check(label+" no pending binders",pending.length===0);return{map,events};}
 const packet=JSON.parse(I.packet),R=JSON.parse(I.author_reproduction),F=I.files;
 pin("Frozen packet",I.packet,I.packet_pin);pin("Author reproduction",I.author_reproduction,packet.reproduction);
 for(const[k,p]of Object.entries(packet.members))pin("Whole member "+k,F[k],p);
 const B=JSON.parse(F.build_inputs),D=B.dependencies,source=F.source,audit=F.audit;
 for(const[k,v]of Object.entries(D))pin("Complete dependency "+k,v.raw,v.pin);
 pin("Exact public canonical authority",I.prefix_source,I.prefix_source_pin);
 const rich=D.rich_source.raw,center=D.center_source.raw,table=D.two_rank_source.raw,glue=D.glue_source.raw,foundation=D.foundation.raw;
 const rn="actual196_older_third_group3_matched_nine_exit",en="actual196_older_third_centered_f_shape",cn="physical_matched_nine_exact_center",tn="actual196_incoming_clock00111_two_rank_refined";
 const sig=X.signature(source,en),ps=X.signature(rich,rn),cs=X.signature(center,cn),ts=X.signature(table,tn),as=X.signature(audit,"",true);
 const names=["t","c","b","f","a","e","d","C","B","U","V","W","L","r","hc","hb","hf","ha","he","hd","hL","hr0","hr1","hcurrent"];
 equal("All original24 names",JSON.stringify(binders(sig.header,en).map(x=>x.name)),JSON.stringify(names));
 equal("Whole original domain literal",sig.binders,ps.binders);
 equal("Whole audit domain literal",sig.binders,as.binders);
 equal("Whole audit result literal",sig.result,as.result);
 const meta=JSON.parse(F.endpoints);equal("Complete metadata header",sig.header.trimEnd(),meta.endpoints[0].complete_header);
 equal("Full24 metadata arity",meta.endpoints[0].arguments,24);
 equal("Single public endpoint",JSON.stringify([...source.matchAll(/^theorem (\w+)/gm)].map(m=>m[1])),JSON.stringify([en]));
 contains("Audit explicit full24 application",audit,"exact P196.Direct196Nongrowth.ActualElevenOlderThirdCenteredShape."+en+" "+names.join(" "));
 check("No proof oracle",!/\b(?:sorry|admit|axiom|native_decide|unsafe|extern)\b/.test(source));
 equal("Four direct imports",JSON.stringify(source.match(/^import .+$/gm)),JSON.stringify(["import P196.Direct196Nongrowth.ActualElevenOlderThirdGroupThreeMatchedNineExit","import P196.Direct196Nongrowth.ResidualThirdMatchedNineCenter","import P196.Direct196Nongrowth.ActualElevenTwoRankRefinedClock00111","import P196.Direct196Nongrowth.CenteredFirstHitSameRows"]));
 contains("Explicit autoImplicit false",source,"set_option autoImplicit false");
 contains("backCarry scope",source,"open DecimalDigits FoldedDecimal DecimalZeroGap");
 for(const n of["same_canonical_next_columns","same_actual_adjacent_columns"])equal("Whole local canonical helper "+n,decl(source,n),decl(rich,n));
 contains("Correct orbit_add namespace",decl(source,"same_actual_adjacent_columns"),"LychrelCertificates.orbit_add 196 (t-q) 1");
 contains("Exact canonical_columns_agree public header",I.prefix_source,"theorem canonical_columns_agree (n : Nat) (d e : Nat → Nat) (L W : Nat)\n    (hd : Canonical n d L) (he : Canonical n e W) :\n    L = W ∧ ∀ i, i < L → columnSum d L i = columnSum e W i");
 const projected=X.project(ps.result,Array(17).fill(1));
 const qualified=ts.result.replace(/(?<!\.)\bretainedTriples\b/g,"ActualElevenTwoRankRefinedClock00111.retainedTriples").replace(/(?<!\.)\bretainedQuadruples\b/g,"ActualElevenTwoRankRefinedClock00111.retainedQuadruples");
 same("Exact seventeen first projections",projected,qualified);
 contains("Literal seventeen projections used",source,"have hTwo := hOld"+".1".repeat(17)+"\n");
 const two=chain(projected),cp=chain(two[0]),clock=chain(cp[0]),cb=chain(cp[1]);
 equal("Two-rank result fields",two.length,5);equal("Clock parent fields",cp.length,5);equal("F/A clock record fields",clock.length,14);equal("C/B record fields",cb.length,10);
 same("A-prefix authority",clock[1],"wordPrefix (columnSum a V) 5=[9,16,11,9,r+7]");
 same("Original U=B",clock[9],"U=B");same("Original B nongrowth",clock[11],"carry (columnSum b B) B=0");
 same("Original B=C",cb[3],"B=C");same("Original C nongrowth",cb[4],"carry (columnSum c C) C=0");
 contains("Original24 parent application",source,rn+"\n      "+names.join(" "));
 const tableRows=X.parseLiteral(table,"retainedQuadruples");equal("Existing table eleven entries",tableRows.length,11);
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),tableProjection=[];
 for(let i=0;i<tableRows.length;i++){const p=tableRows[i],ante=eq(p[0],[9,16,11,9,13])&&eq(p[3],[4,14,2,16,8]);check("Existing literal row projection "+i,!ante||eq(p[1],[18,16,13,5,17]),{row:p,antecedent:ante});tableProjection.push({index:i,antecedent:ante,F:p[1]});}
 equal("One matching existing row",tableProjection.filter(x=>x.antecedent).length,1);
 contains("Correct tuple fourth/second projection",source,"p.2.2.2=[4,14,2,16,8] →\n            p.2.1=[18,16,13,5,17]");
 contains("Actual membership consumed",source,"((List.all_eq_true.mp hProjection) (aa,ff,bb,cc) hMem)");
 contains("r6 retained prefix substitution",source,"simpa only [hr6, Nat.reduceAdd] using hAPrefix");

 let append=X.project(ps.result,[2]);
 for(const g of["r = 6","columnSum d L 5 = 14","wordPrefix (columnSum c C) 5 = [4,14,2,16,8]"])append=arrow(append,g,"Parent result guard "+g);
 const parentNames=["_hA14","_hE9","j","k","J","K","hRows","m","N","hM","_hMNot0","_hMNot1","_hMNot2","_hCorner","_s","_P","_hSRecord","_v","_R","_hVRecord","w","Q","hWRecord","hExtra"];
 const parent=unpack(append,parentNames,"Original witness unpack"),rows=chain(parent.map.hRows),mr=chain(parent.map.hM),wr=chain(parent.map.hWRecord);
 equal("Original hRows fifteen fields",rows.length,15);equal("Original hM twelve fields",mr.length,12);
 const rowExpected=["Canonical (orbit 196 (t-6)) j J","Canonical (orbit 196 (t-7)) k K","J=C","K=J","wordPrefix (columnSum j J) 5=[2,7,1,8,4]","wordPrefix (columnSum k K) 5=[1,3,10,13,11]","carry (columnSum j J) J=0","carry (columnSum k K) K=0","columnSum k K 5=12","carry (columnSum k K) 6=1","carry (columnSum j J) 6=0","carry (columnSum c C) 6=1","carry (columnSum b B) 6=0","backCarry (columnSum j J) J 6=1"];
 rowExpected.forEach((x,i)=>same("SAME hRows field "+i,rows[i],x));
 ["Canonical (orbit 196 (t-8)) m N","K=N+1","L=N+4","13≤N","17≤L"].forEach((x,i)=>same("SAME hM field "+i,mr[i],x));
 same("Actual M growth",mr[6],"carry (columnSum m N) N=1");
 same("Actual M to K",mr[7],"(∀ i, i < K → nextColumns (columnSum m N) N i = columnSum k K i)");
 same("Actual M5 match",mr[9],"columnSum m N 5=6+9*backCarry (columnSum m N) N 5");
 same("Actual M low6 match",mr[10],"carry (columnSum m N) 6=backCarry (columnSum m N) N 5");
 same("Same original W canonical",wr[0],"Canonical (orbit 196 (t-11)) w Q");
 const six=X.split(rows[14],"∨").map(chain);
 ["backCarry (columnSum k K) K 6=0","backCarry (columnSum c C) C 6=0","backCarry (columnSum b B) B 6=1"].forEach((x,i)=>same("Existing F6 back port "+i,six[0][4+i],x));
 same("Existing F15 alternative stays explicit",six[1][0],"columnSum f U 5=15");
 contains("F15 excluded only under hF6",source,"(hFifteen.1.symm.trans hF6)");
 let extra=arrow(parent.map.hExtra,"columnSum m N 1=11","Existing M1 guard");
 const extras=unpack(extra,["_x","_T","_hx","_hT12","_hXW","_hPred","_hSix","_hFive","_hPairs","_hXGrow","_hQT","_hClocks","_hNT","_hLT","_hForbidden","_hSurvives","_hUniform","_hExistingFifteen","hSeventh","hExitExisting"],"Existing group records");
 let exit=extras.map.hExitExisting;for(const g of["wordPrefix (columnSum w Q) 6=[1,6,8,5,6,14]","columnSum f U 5=6"])exit=arrow(exit,g,"Existing exit guard "+g);
 const er=chain(exit);equal("Existing exit eight fields",er.length,8);
 same("Original F6 equals9 projection",chain(er[0])[4],"(columnSum f U) 6=9");
 const details=exists(er[7]),df=chain(details.body),rf=chain(df[0]),os=chain(rf[0]);
 equal("Retained matchedStop name",details.names.join(","),"matchedStop");equal("Detailed stop rich/midpoint pair",df.length,2);
 equal("Rich stop eight fields",rf.length,8);
 same("Original stop lower",os[0],"7≤matchedStop");same("Original non-nine",os[2],"(columnSum k K) matchedStop≠9");
 same("Original earlier interval",os[3],"(∀ matchedColumn,7≤matchedColumn→matchedColumn<matchedStop→(columnSum k K) matchedColumn=9)");
 same("Original strict stop room",rf[1],"matchedStop<N-5");same("Original midpoint retained",df[1],"2*matchedStop≤N");
 check("Complete canonical-map block is literal in both source and parent",source.includes(B.fragments.mapBlock)&&rich.includes(B.fragments.mapBlock),U.pin(B.fragments.mapBlock));
 const centerCall=source.slice(source.indexOf("    ResidualThirdMatchedNineCenter.physical_matched_nine_exact_center"),source.indexOf("  obtain ⟨cut, hCutRich"));
 const oldCall=rich.slice(rich.indexOf("    ResidualThirdMatchedNineMidpoint.physical_matched_nine_first_exit_midpoint"),rich.indexOf("  have hRich := hWrapped.1"));
 equal("Exact full37 application changes only endpoint",centerCall.replace("ResidualThirdMatchedNineCenter.physical_matched_nine_exact_center","ResidualThirdMatchedNineMidpoint.physical_matched_nine_first_exit_midpoint"),oldCall);
 const actualArgs=words(centerCall.trim()).slice(1),formalArgs=binders(cs.header,cn);
 equal("Full37 caller arity",actualArgs.length,37);equal("Full37 supplier arity",formalArgs.length,37);
 const expectedArgs=["(columnSum m N)","(columnSum k K)","(columnSum j J)","(columnSum c C)","(columnSum b B)","(columnSum f U)","N","(backCarry (columnSum m N) N 5)","hmAdm","hkN","hjN","hcN","hbN","(by omega)","hMGrow","hKZeroN","hJZeroN","hCZeroN","hBZeroN","hMKAt","hKJAt","hJCAt","hCBAt","hBFAt","hMFive","hMLowMatch","hKLow","hJLow","hCLow","hBLow","hKBackN","hJBackN","hCBackN","hBBackN","hM6","hN13","hK5"];
 actualArgs.forEach((a,i)=>same("Actual center arg "+(i+1)+" "+formalArgs[i].name,a,expectedArgs[i]));
 const ce=exists(X.project(cs.result,[2])),cf=chain(ce.body),cr=chain(cf[0]),cstop=chain(cr[0]);
 equal("Center supplier cut binder",ce.names.join(","),"cut");equal("Center supplier three appended fields",cf.length,3);
 same("Center non-nine uses SAME k",cstop[2],"k cut≠9");same("Center earlier interval",cstop[3],"(∀ i,7≤i→i<cut→k i=9)");
 const centerRows=chain(arrow(cf[2],"N=2*cut","Center equality guarded"));
 same("Center F16 fifth projection",centerRows[4],"f cut=16");
 same("All earlier F9 carried by supplier",cr[3],"(∀ i,7≤i→i<cut→k i=9∧j i=9∧c i=9∧b i=9∧f i=9)");
 contains("Earlier cut contradiction",source,"(hCut.2.2.1 (hMatched.2.2.2.1 cut hCut.1 hEarlier))");
 contains("Later cut contradiction",source,"(hMatched.2.2.1 (hCut.2.2.2.1 matchedStop hMatched.1 hLater))");
 contains("SAME cut substitution precedes returned witness",source,"  subst cut\n  refine ⟨matchedStop");
 contains("Midpoint is old matched witness midpoint",source,"hMatched.2.2.1,hMatched.2.2.2.1,hMatchedMid,?_⟩");
 contains("Index6 F9 from original frame",source,"exact hSixFrame.2.2.2.2.1");
 contains("Index7 onward exact same rich interval",source,"(hCutRich.2.2.2.1 i (by omega) hBefore).2.2.2.2");
 contains("Exact center F16 projection",source,"hCenterRows.2.2.2.2.1");
 contains("Canonical supplied f width rewritten",source,"simpa only [hUCenter] using hf");
 contains("Admissible retains original columnSum f U",source,"have hfAdmCenter : Admissible (2*matchedStop+1) (columnSum f U)");
 contains("Coefficient function not reselected",source,"rw [← hUCenter]\n    exact hfAdm");
 contains("Five literal prefix coordinates",source,"have h4 := List.cons.inj h3.2");
 const lower=X.signature(glue,"actual_center_cut_lower");
 equal("Late supplier full5",binders(lower.header,"actual_center_cut_lower").length,5);
 same("Late supplier exact conclusion",lower.result,"14≤cut");
 contains("Late supplier exact application",source,"CenteredFirstHitSameRows.actual_center_cut_lower t matchedStop f hLate hfCenter");
 contains("Foundation width inequality",foundation,"K+11 ≤ 4*W ∧ 2*W ≤ K+7");
 contains("Foundation canonical admissibility",foundation,"(hc : Canonical n d L) : Admissible L (columnSum d L)");
 equal("Derived t>=27 from N>=13 and 2L<=t+7",2*(13+4)-7,27);
 equal("Late t>=104 gives cut>=14",Math.ceil(((104-3+11)/4-1)/2),14);

 let result=sig.result;
 for(const g of["r=6","columnSum d L 5=14","wordPrefix (columnSum c C) 5=[4,14,2,16,8]"])result=arrow(result,g,"Public conclusion guard "+g);
 const witness=exists(result),out=chain(witness.body);
 equal("SAME eight witness names",JSON.stringify(witness.names),JSON.stringify(["j","k","m","w","J","K","N","Q"]));
 equal("Outer result twelve fields",out.length,12);
 const outerExpected=["Canonical (orbit 196 (t-6)) j J","Canonical (orbit 196 (t-7)) k K","Canonical (orbit 196 (t-8)) m N","Canonical (orbit 196 (t-11)) w Q","J=N+1","K=N+1","C=N+1","B=N+1","U=N+1","L=N+4","wordPrefix (columnSum f U) 5=[18,16,13,5,17]"];
 outerExpected.forEach((x,i)=>same("Public outer field "+i,out[i],x));
 let guarded=out[11];for(const g of["columnSum m N 1=11","wordPrefix (columnSum w Q) 6=[1,6,8,5,6,14]","columnSum f U 5=6"])guarded=arrow(guarded,g,"Public inner guard "+g);
 const stop=exists(guarded),so=chain(stop.body);equal("One actual cut output",stop.names.join(","),"cut");equal("Cut output six fields",so.length,6);
 ["7≤cut","cut<N-5","columnSum k K cut≠9","(∀ i,7≤i→i<cut→columnSum k K i=9)","2*cut≤N"].forEach((x,i)=>same("Public stop field "+i,so[i],x));
 const shape=chain(arrow(so[5],"N=2*cut","Public shape equality remains conditional"));equal("Full centered shape13",shape.length,13);
 ["U=2*cut+1","L=2*cut+4","Canonical (orbit 196 (t-3)) f (2*cut+1)","Admissible (2*cut+1) (columnSum f U)","columnSum f U 0=18","columnSum f U 1=16","columnSum f U 2=13","columnSum f U 3=5","columnSum f U 4=17","columnSum f U 5=6","(∀ i,6≤i→i<cut→columnSum f U i=9)","columnSum f U cut=16","(110≤t+6→14≤cut)"].forEach((x,i)=>same("Public shape field "+i,shape[i],x));
 check("No extra caller late/group/F5 premise",!/\b(?:Palindrome|FullProfiledRun|hLate|hGroup|hF6)\b/.test(sig.binders));
 check("No generic F15 shape promotion",!sig.result.includes("columnSum f U 5=15"));
 for(const k of["center_peer","glue_peer"]){pin("Genuine retained peer "+k,I[k].raw,I[k].pin);const r=JSON.parse(I[k].raw);check("Retained peer passes "+k,r.passed===true||r.passed>0);}
 equal("Center peer191 retained without replay",JSON.parse(I.center_peer.raw).passed,191);
 const notes=[
 ["Full24","All24 original caller declarations are byte-identical to richR3; r6, D5, third-prefix, group and F5 guards remain conclusion-side."],
 ["Consequence","This endpoint is a narrow consequence. The unchanged whole richR3 parent is still available through its imported theorem; no replacement or narrowing of that parent is claimed."],
 ["Parent projections","Seventeen first projections recover the exact retained two-rank result, including its same A/F/B/C tuple membership."],
 ["Existing table","The accepted eleven-entry list is only projected. Its unique matching A/C row gives F[18,16,13,5,17]; no predecessor/census generator was replayed."],
 ["SAME history","The single retained parent supplies j,k,m,w and all widths. No canonical witness is independently reselected."],
 ["Private names","Both required canonical-map helper bodies are copied literally and locally visible; the public canonical_columns_agree definition is bound separately."],
 ["Actual edges","M→K comes from the retained record; K→J→C→B→F follow exact adjacent canonical times and width equalities."],
 ["Time and room","N>=13, L=N+4 and the accepted width inequality derive t>=27 internally, covering all time subtractions."],
 ["Full37","All37 call expressions exactly match the prior midpoint application, with only the public supplier endpoint changed."],
 ["Carry frame","All lower/back carries come from the existing F5=6 row. The F15 row is dismissed only after the F6 guard is introduced."],
 ["SAME cut","Either strict order between two first non-nine positions contradicts the other earlier-nine interval; equality transports the center result to original matchedStop."],
 ["Equality retained","N=2cut remains an explicit conditional arm. The existing unconditional midpoint inequality2cut<=N is retained."],
 ["Whole F interval","The original six-frame supplies F6=9; the full rich interval supplies all later i<cut; the exact center tuple supplies Fcut=16."],
 ["Original F function","Admissibility keeps columnSum f U while rewriting only the established width to2cut+1."],
 ["Late guard","The public cut-lower supplier is applied under110<=t+6 on the conclusion side; no late-time caller premise is added."],
 ["Literal audit","The imported audit repeats all24 binders and the complete result, with a literal24-argument endpoint application."],
 ["Scope","No F5=15 centered shape, terminal contradiction, new first-hit hypothesis or actual reachability claim is promoted."],
 ["Review boundary","Independent static source/API/semantic checks only. Author builder/checker, old table generation, graph, host, native, provider originals and refs remain untouched."]
 ];for(const[topic,detail]of notes)findings.push({topic,detail});
 const report={schema:"p196-independent-actual-centered-shape-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks_passed:checks.length,findings_count:findings.length,candidate:{packet:U.pin(I.packet),source:U.pin(source),audit:U.pin(audit)},checks,findings,
 complete_public_header:sig.header,complete_imported_audit:audit,original24_domain:sig.binders,parent17_projection:projected,
 retained_clock_fields:clock,retained_CB_fields:cb,existing_eleven_table:tableRows,table_projection:tableProjection,
 complete_parent_witness_bindings:parent.events,complete_extra_bindings:extras.events,retained_rows:rows,retained_M_record:mr,retained_W_record:wr,existing_detailed_stop:er[7],
 complete_physical37_call:actualArgs.map((actual,i)=>({position:i+1,formal:formalArgs[i],actual})),
 complete_center_supplier_type:cs.type,center_result_fields:centerRows,public_center_shape:shape,
 reused_authorities:R.exact_dependencies,peer_bindings:{center:I.center_peer.pin,glue:I.glue_peer.pin},
 parent_review_qualification:I.parent_review_qualification,
 reviewer_history:I.reviewer_history||[],operations:{author_builder:0,author_checker:0,old_census:0,old_table_generation:0,old_graph:0,model_search:0,host:0,Lean_native:0,provider_original:0,refs:0,activation:0},
 qualification:"Source/API/semantic review only. This source and new imported suppliers require separate native compilation, same-object replay and full imported audits."};
 return {report:json(report)};
}
