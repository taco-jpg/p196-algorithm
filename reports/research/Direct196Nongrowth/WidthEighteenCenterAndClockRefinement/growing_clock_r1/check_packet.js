const H=(()=>{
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

function textPin(s){const a=utf8(s);return {bytes:a.length,sha256:sha256(a),git_blob:gitBlob(a)};}
;return {textPin,b64decode,sha256,gitBlob};})();
const U=(()=>{function p196TwelveTools(H) {
  const json = x => JSON.stringify(x, null, 2) + "\n";
  const esc = x => x.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
  const count = (s,x) => s.split(x).length-1;
  function one(s,oldText,newText,label) {
    if (count(s,oldText)!==1) throw Error(label+": expected one occurrence");
    return s.replace(oldText,newText);
  }
  function balanced(s) {
    const stack=[], close={")":"(","]":"[","}":"{"};
    for (let i=0;i<s.length;i++) {
      const c=s[i];
      if ("([{".includes(c)) stack.push(c);
      else if (")]}".includes(c)) {
        if(stack.pop()!==close[c]) throw Error("unbalanced delimiters at "+i);
      }
    }
    if(stack.length) throw Error("unclosed delimiters");
    return true;
  }
  function signature(s, name, kind="theorem") {
    const re = kind==="example" ? /^example\b/gm : new RegExp("^(?:private )?"+kind+" "+esc(name)+"\\b","gm");
    const m=re.exec(s); if(!m) throw Error("declaration absent "+name);
    const start=m.index, after=start+m[0].length;
    const stack=[], close={")":"(","]":"[","}":"{"};
    let colon=-1, end=-1;
    for(let i=after;i<s.length;i++) {
      const c=s[i];
      if(!stack.length && colon<0 && c===":" && s[i+1]!=="=") colon=i;
      if(!stack.length && s.slice(i,i+5)===":= by") { end=i; break; }
      if("([{".includes(c)) stack.push(c);
      else if(")]}".includes(c)) {
        if(stack.pop()!==close[c]) throw Error("header mismatch "+name+" at "+i);
      }
    }
    if(colon<0||end<0) throw Error("header boundary "+name);
    const binderText=s.slice(after,colon), names=[], groups=[];
    for(let i=0;i<binderText.length;) {
      if(/\s/.test(binderText[i])) {i++;continue;}
      if(!"([{".includes(binderText[i])) throw Error("unexpected binder token "+name);
      const b=i, st=[binderText[i++]];
      while(st.length && i<binderText.length) {
        const c=binderText[i++];
        if("([{".includes(c)) st.push(c);
        else if(")]}".includes(c) && st.pop()!==close[c]) throw Error("binder mismatch");
      }
      const g=binderText.slice(b,i), j=g.indexOf(":");
      if(j<0) throw Error("untyped binder "+g);
      const ns=g.slice(1,j).trim().split(/\s+/);
      names.push(...ns);groups.push(g);
    }
    return {start,after,colon,end,header:s.slice(start,end),binderText,groups,names,
      source_type:s.slice(after,end).trim(),returnType:s.slice(colon+1,end).trim()};
  }
  function decl(s,name) {
    const re=new RegExp("^(?:private )?(?:theorem|def) "+esc(name)+"\\b","gm");
    const m=re.exec(s);if(!m) throw Error("missing helper "+name);
    const n=/^(?:(?:private )?(?:theorem|def)\b|#print\b|end\b)/gm;
    n.lastIndex=m.index+m[0].length;
    const next=n.exec(s),end=next?next.index:s.length;
    return s.slice(m.index,end).trimEnd()+"\n";
  }
  function replaceNames(s,map) {
    return s.replace(/\b[A-Za-z_][A-Za-z0-9_']*\b/g,x=>Object.prototype.hasOwnProperty.call(map,x)?map[x]:x);
  }
  function exactPin(text,pin,label) {
    const a=H.textPin(text);
    for(const k of ["bytes","sha256","git_blob"]) if(pin[k]!==undefined&&a[k]!==pin[k]) throw Error(label+" "+k);
    return a;
  }
  return {json,esc,count,one,balanced,signature,decl,replaceNames,exactPin};
}
;return p196TwelveTools;})()(H);



 function independentInverse(p){
  let states=[{word:[],low:0,back:0}];
  for(const value of p){
   const next=[];
   for(const s of states)for(let a=0;a<=18;a++)for(let z=0;z<=1;z++)
    if(Math.floor((a+z)/10)===s.back&&value===(a+s.low)%10+(a+z)%10)
     next.push({word:[...s.word,a],low:Math.floor((a+s.low)/10),back:z});
   states=next;
  }
  const non=states.map(s=>s.word).filter(w=>(w[0]??0)>0);
  if(!p.length||p[0]<=0||p[0]>10)return non;
  const a0=p[0]<=9?p[0]+9:9;
  states=[{word:[a0],previous:a0,low:Math.floor(a0/10),back:1}];
  for(const value of p.slice(1)){
   const next=[];
   for(const s of states)for(let a=0;a<=18;a++)for(let z=0;z<=1;z++)
    if(Math.floor((s.previous+z)/10)===s.back&&value===(a+s.low)%10+(s.previous+z)%10)
     next.push({word:[...s.word,a],previous:a,low:Math.floor((a+s.low)/10),back:z});
   states=next;
  }
  return non.concat(states.filter(s=>[0,1].some(z=>Math.floor((s.previous+z)/10)===s.back)).map(s=>s.word));
 }

function clockFiniteChecks(input,built,C,eq,key,sort){
 const port=new Function(input.inverse_program)(),code=w=>w.reduce((n,d)=>19*n+d,1),rows=input.rank_nodes.slice().sort((a,b)=>code(a.word)-code(b.word)),by=new Map(rows.map(r=>[key(r.word),r])),roots=new Set(input.cut_roots.map(key));
 C("Exact clock-fork input schema",input.schema==="p196-third-growing-two-clock-build-input-v1");
 C("Complete133-node33-root certificate",rows.length===133&&by.size===133&&roots.size===33&&input.cut_roots.length===33);
 function tree(a){if(!a.length)return null;const i=Math.floor(a.length/2);return{r:a[i],l:tree(a.slice(0,i)),h:tree(a.slice(i+1))};}
 const tr=tree(rows);
 function lookup(t,w){if(!t)return null;const a=code(w),b=code(t.r.word);return a<b?lookup(t.l,w):b<a?lookup(t.h,w):eq(w,t.r.word)?t.r.rank:null;}
 let edges=0;
 for(let j=0;j<rows.length;j++){
  const r=rows[j],ps=port.prefixPredecessors(r.word);edges+=ps.length;
  C("Complete incoming row "+j,eq(ps,r.predecessors),r);
  C("Separate iterative carry crosscheck "+j,eq(sort(ps),sort(independentInverse(r.word))));
  C("All edges stay inside and strictly decrease rank "+j,ps.every(w=>by.has(key(w))&&by.get(key(w)).rank<r.rank));
  C("Actual width-six reflection conflict "+j,r.word.length===6&&(r.word[0]!==r.word[5]||r.word[1]!==r.word[4]||r.word[2]!==r.word[3]));
  C("Exact full-word lookup "+j,lookup(tr,r.word)===r.rank);
  C("Literal checked-row kernel obligation "+j,U.decl(built.genericSource,"checked_node_"+j)===`private theorem checked_node_${j} :
    checkRow rankTree SevenColumn.prefixPredecessors ${JSON.stringify(r.word)} ${r.rank} = true := by
  decide
`);
 }
 C("Exactly105 edges and maximum rank7",edges===105&&Math.max(...rows.map(r=>r.rank))===7);
 input.cut_roots.forEach((w,j)=>C("Root rank at most7 "+j,lookup(tr,w)!==null&&lookup(tr,w)<=7,{word:w,rank:lookup(tr,w)}));
 C("Root roles are19 immediate and14 earlier",input.root_roles.filter(r=>r.role==="u-predecessor").length===19&&input.root_roles.filter(r=>r.role==="exception-predecessor").length===14);
 C("Fixed root roles match exact certificate",input.root_roles.every(r=>roots.has(key(r.word))&&lookup(tr,r.word)===r.rank));
 for(const n of ["sixWidthConflict","conflict_width_seven","numeric_six_time_le_rank"]){
  const copied=U.decl(input.six_rank_supplier_source,n);
  C("Literal six-rank supplier body "+n,U.decl(built.genericSource,n)===copied);
  C("Exact copied-body provenance "+n,eq(H.textPin(copied),input.copy_provenance[n]));
 }
 const rankSig=U.signature(built.genericSource,input.generic.endpoint);
 C("Generic exact eight arguments",eq(rankSig.names,["n","t","hn","ht","d","L","hd","hL"]));
 C("Uniform numeric time and actual width hypotheses",rankSig.binderText.includes("(hn : 0 < n)")&&rankSig.binderText.includes("(ht : 8 ≤ t)")&&rankSig.binderText.includes("(hd : Canonical (orbit n t) d L)")&&rankSig.binderText.includes("(hL : 6 ≤ L)"));
 C("No extra prefix or clock input in generic theorem",rankSig.returnType==="wordPrefix (columnSum d L) 6 ∉ cutRoots"&&rankSig.groups.length===7);
 C("Root rank bound and time contradiction match",built.genericSource.includes("checkInitial rankTree 7 w")&&built.genericSource.includes("numeric_six_time_le_rank\n    rankTree checked_rows checked_widths n hn t d L r hd hL hRank"));
 const pairs=[],triples=[];
 for(const u of input.twelve_prefixes){
  const ps=port.prefixPredecessors(u);
  C("Full immediate row separate inverse "+key(u),eq(sort(ps),sort(independentInverse(u))));
  for(const v of ps)if(!roots.has(key(v)))pairs.push([u,v]);
 }
 C("Exactly32 initial incoming possibilities",input.twelve_prefixes.reduce((n,u)=>n+port.prefixPredecessors(u).length,0)===32);
 C("Exactly13 retained correlated immediate pairs",eq(pairs,input.thirteen_pairs)&&pairs.length===13);
 C("Every current U prefix remains represented",input.twelve_prefixes.every(u=>pairs.some(p=>eq(p[0],u))));
 C("Nineteen first-step candidates are exactly excluded",32-pairs.length===19&&input.root_roles.filter(r=>r.role==="u-predecessor").every(r=>input.twelve_prefixes.some(u=>port.prefixPredecessors(u).some(v=>eq(v,r.word)))));
 for(const [u,v]of pairs){
  const ps=port.prefixPredecessors(v);
  C("Full next row separate inverse "+key(v),eq(sort(ps),sort(independentInverse(v))));
  for(const w of ps)if(!roots.has(key(w)))triples.push([u,v,w]);
 }
 C("Exactly20 retained correlated triples",eq(triples,input.twenty_triples)&&triples.length===20);
 const ng=triples.filter(p=>p[1][0]===5),gg=triples.filter(p=>p[1][0]===9);
 C("Twelve nongrowing and eight growing correlated triples",ng.length===12&&gg.length===8);
 C("Each nongrowing immediate row has exactly one earlier row",pairs.filter(p=>p[1][0]===5).every(p=>triples.filter(q=>eq(q[0],p[0])&&eq(q[1],p[1])).length===1));
 C("The only exceptional immediate prefix is exact",pairs.filter(p=>p[1][0]===9).length===1&&eq(pairs.find(p=>p[1][0]===9),[[10,2,3,6,13,10],[9,12,9,15,16,12]]));
 for(let i=0;i<triples.length;i++){
  const [u,v,w]=triples[i],ng1=port.noOverflowPred(u,0,0).some(x=>eq(x,v)),gg1=port.overflowPred(u).some(x=>eq(x,v)),ng2=port.noOverflowPred(v,0,0).some(x=>eq(x,w)),gg2=port.overflowPred(v).some(x=>eq(x,w));
  C("Actual correlated two-step relation "+i,port.prefixPredecessors(u).some(x=>eq(x,v))&&port.prefixPredecessors(v).some(x=>eq(x,w)),{u,q16:v,q17:w});
  C("The two incoming clocks agree "+i,(ng1&&ng2&&!gg1&&!gg2)||(gg1&&gg2&&!ng1&&!ng2));
  C("Whole exterior clock classification "+i,u[0]===10&&((v[0]===5&&w[0]===2&&ng1&&ng2)||(v[0]===9&&w[0]===18&&gg1&&gg2)));
 }
 C("All20 triples are distinct",new Set(triples.map(JSON.stringify)).size===20);
 C("Both original U fifth alternatives remain",input.twelve_prefixes.some(w=>w[5]===1)&&input.twelve_prefixes.some(w=>w[5]===10));
 const literal="["+triples.map(p=>"("+p.map(w=>JSON.stringify(w)).join(",")+")").join(",")+"]";
 C("Literal actual source table contains complete20 rows",U.decl(built.actualSource,"twentyTriples").includes(literal));
 C("Expanded actual audit uses complete20 rows",built.actualAudit.includes(literal)&&!built.actualAudit.includes("twentyTriples"));
 C("Generic audit uses exact33 roots",built.genericAudit.includes(JSON.stringify(input.cut_roots))&&!built.genericAudit.includes("∉ cutRoots"));
 for(const name of ["incoming_pairs","incoming_triples","clock_forms"])C("Finite source guard has actual decide proof "+name,U.decl(built.actualSource,name).includes("= true := by\n  decide"));
 return{nodes:133,edges:105,roots:33,max_rank:7,first_candidates:32,first_kept:13,triples:20,nongrowing_triples:12,growing_triples:8,root_ranks:input.root_roles,triples_literal:input.twenty_triples};
}
function clockActualChecks(input,built,C,eq){
 const a=U.signature(built.actualSource,input.actual.endpoint),p=U.signature(input.parent_source,"actual196_older_third_growing_earlier_chain");
 const orig=input.accepted_api_sources["P196.Direct196Nongrowth.ActualElevenOlderIncomingForks"].text,om=/^theorem ([A-Za-z0-9_']+)/m.exec(orig),o=U.signature(orig,om[1]);
 const auditSig=(s,n)=>{const t=s.replace(/^example\b/m,"theorem "+n);return U.signature(t.slice(0,t.lastIndexOf(":="))+" := by\n skip\n",n);};
 const pa=auditSig(input.parent_audit,"parent_audit"),aa=auditSig(built.actualAudit,"current_audit");
 C("All original24 binders remain literal",a.names.length===24&&a.binderText===p.binderText&&a.binderText===o.binderText);
 C("Entire3968 parent conclusion retained",a.returnType===("("+p.returnType+") ∧\n"+built.extra).trim());
 C("Full literal parent imported audit retained",aa.returnType===("("+pa.returnType+") ∧\n"+built.auditExtra).trim()&&aa.binderText===a.binderText);
 const marker="                  ∃ (u : Nat → Nat) (U0 : Nat),\n",at=input.parent_extra.indexOf(marker)+marker.length,rec=input.parent_extra.slice(at,-2).trim();
 C("Exact same original J/K/M/S/V/W/X/Y/Z prefix",built.extra.startsWith(input.parent_extra.slice(0,at)));
 C("Exact complete SAME U record preserved",built.retained_U_record===rec&&built.extra.includes("("+rec+") ∧\n"));
 C("Whole parent extension inverse is exact",built.extra.replace("                    ("+rec+") ∧\n                    "+input.actual.suffix+"))",input.parent_extra.slice(at))===input.parent_extra);
 const amarker="                  ∃ (u : Nat → Nat) (U0 : Nat),\n",aat=input.parent_audit_extra.indexOf(amarker)+amarker.length,arec=input.parent_audit_extra.slice(aat,-2).trim(),literal="["+input.twenty_triples.map(p=>"("+p.map(w=>JSON.stringify(w)).join(",")+")").join(",")+"]";
 const asuffix=input.actual.suffix.replace("twentyTriples",literal);
 C("Whole literal audit extension inverse exact",built.auditExtra.replace("                    ("+arec+") ∧\n                    "+asuffix+"))",input.parent_audit_extra.slice(aat))===input.parent_audit_extra);
 C("Existing r6/current-six/third guard stays conclusion-side",built.extra.startsWith("    (r = 6 → columnSum d L 5 = 14 →\n      wordPrefix (columnSum c C) 5 = [4,14,2,16,8] →"));
 C("Existing M1=2 guard is preserved",U.count(built.extra,"(columnSum m N 1 = 2 →")===1&&input.actual.proof.includes("intro hM2"));
 C("No new public time, width, clock or prefix premise",a.binderText===o.binderText&&!a.binderText.includes("Q16")&&!a.binderText.includes("Q17"));
 C("Both original F5 alternatives retained",built.extra.includes("columnSum f U 5 = 6")&&built.extra.includes("columnSum f U 5 = 15"));
 C("M-back6 remains unassigned",!built.extra.includes("backCarry (columnSum m N) N 6"));
 const proof=input.actual.proof,helper=input.actual.canonical_helper,outer=input.actual.outer_helper;
 C("Exact current parent used once",U.count(proof,"ActualElevenOlderThirdGrowingEarlierChain.actual196_older_third_growing_earlier_chain")===1);
 C("All24 exact original parent arguments",proof.includes("t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent"));
 C("SAME earlier chain projected without reselection",!proof.includes("canonical_exists")&&proof.includes("hGrowing hM2")&&proof.includes("u, U0, ⟨hu, hZU, hNU, hUP, hUG, hUZ, hClock⟩, ?_⟩"));
 C("Canonical predecessor helper literal from source-only parent",U.decl(built.actualSource,"canonical_previous_six")===U.decl(input.parent_source,"canonical_previous_six"));
 C("Exact canonical helper provenance",eq(H.textPin(U.decl(built.actualSource,"canonical_previous_six")),input.copy_provenance.canonical_previous_six.helper));
 C("Canonical helper source status honest",input.copy_provenance.canonical_previous_six.status.includes("source-only")&&input.copy_provenance.canonical_previous_six.status.includes("pending"));
 C("Helper full source pin bound",eq(H.textPin(input.parent_source),input.copy_provenance.canonical_previous_six.source));
 C("Canonical helper has exact6 arguments",eq(U.signature(built.actualSource,"canonical_previous_six").names,["jtime","d","L","ht","hd","hL"]));
 for(const[k,d,L,h,next]of [["15","u","U0","hu","16"],["16","q16","Q16","h16","17"]]){
  C("SAME canonical actual predecessor at t-"+next,proof.includes("canonical_previous_six (t-"+k+") "+d+" "+L+" (by omega) "+h+" (by omega)"));
  C("Explicit subtraction index normalization t-"+next,proof.includes("rw [show t-"+k+"-1 = t-"+next+" by omega]"));
  C("Uniform rank cut at actual t-"+next,proof.includes("196 (t-"+next+") (by decide) (by omega)"));
 }
 C("Inherited M width gives U width>=10",proof.includes("hN13")&&proof.includes("have hU10Width : 10 ≤ U0 := by omega")&&13-3===10);
 C("Current width gives actual t>=27",proof.includes("numeric196_width_bounds t")&&proof.includes("have ht27 : 27 ≤ t := by omega")&&2*17-7===27);
 C("Both cut times exceed rank7",27-16>=8&&27-17>=8);
 C("Current full canonical agreement preserves t and L",proof.includes("(orbit 196 t) d d0 L L0 hd hd0"));
 C("First predecessor width derived from actual nextWidth",proof.includes("have hQ16 : 9 ≤ Q16")&&proof.includes("unfold nextWidth at h16Width"));
 C("Second predecessor width derived from actual nextWidth",proof.includes("have hQ17 : 8 ≤ Q17")&&proof.includes("unfold nextWidth at h17Width"));
 C("Both actual predecessor widths satisfy helper and cut domains",10>=7&&9>=7&&9>=6&&8>=6);
 C("Correlated first inverse uses actual parent prefix",proof.includes("List.all_eq_true.mp incoming_pairs")&&proof.includes("(wordPrefix (columnSum u U0) 6) hUP")&&proof.includes("hPair hNo16"));
 C("Correlated second inverse uses SAME first pair",proof.includes("List.all_eq_true.mp incoming_triples")&&proof.includes("(wordPrefix (columnSum u U0) 6, wordPrefix (columnSum q16 Q16) 6) hPairs")&&proof.includes("hTriple hNo17"));
 C("Checked complete twenty-row classification instantiated",proof.includes("List.all_eq_true.mp clock_forms")&&proof.includes("hTriples"));
 C("Actual exterior aliases normalized with typed change",proof.includes("change columnSum u U0 0 = 10 ∧")&&proof.includes("columnSum q16 Q16 0 = 5 ∧ columnSum q17 Q17 0 = 2")&&proof.includes("columnSum q16 Q16 0 = 9 ∧ columnSum q17 Q17 0 = 18"));
 const os=U.signature(built.actualSource,"outer_nine_to_ten_grows");
 C("New clock helper has exact five arguments",eq(os.names,["q","L","ha","hOuter","hNext"]));
 C("Clock helper actual domain and output",os.binderText.includes("(ha : Admissible L q)")&&os.binderText.includes("(hOuter : q 0 = 9)")&&os.binderText.includes("(hNext : nextColumns q L 0 = 10)")&&os.returnType==="carry q L = 1");
 C("Clock helper uses public no-overflow column equation",outer.includes("next_column_no_overflow q L 0 ha.1 ha.2.2.2.1 hZero"));
 C("Actual low carry normalized directly",outer.includes("change (q 0+0)/10 = 0")&&outer.includes("rw [hOuter]\n    have hC0")&&!outer.includes("\n      decide\n"));
 C("No-overflow contradiction has explicit actual rewrites",outer.includes("rw [hNext, hOuter, hLow, hC0, hZero] at hCol"));
 C("Helper's no-overflow scalar equation is impossible",([0,1].every(back=>10!==2*9+back)));
 C("Bounded carry and nonzero force exactly one",outer.includes("carry_bounded q L ha.2.2.1 L")&&outer.includes("by_cases hZero : carry q L = 0"));
 C("Both nongrowth proofs use exact small-outer API",U.count(proof,"NormalizationBridge.outer_small_no_overflow")===2&&proof.includes("(columnSum q16 Q16) Q16 hA16")&&proof.includes("(columnSum q17 Q17) Q17 hA17"));
 C("Growing first predecessor uses actual U outer10 edge",proof.includes("outer_nine_to_ten_grows (columnSum q16 Q16) Q16 hA16 h16Outer\n        ((h16U 0 (by omega)).trans hUOuter)"));
 C("Growing earlier predecessor uses public large-outer API",proof.includes("OverflowNormalizationNine.outer_large_overflow\n        (columnSum q17 Q17) Q17 hA17 (by omega)"));
 C("Both exact admissibilities obtained from canonical witnesses",proof.includes("(orbit 196 (t-16)) q16 Q16 h16")&&proof.includes("(orbit 196 (t-17)) q17 Q17 h17"));
 C("Nongrowing width identities derived from actual outputs",proof.includes("simpa [nextWidth, h16Zero] using h16Width")&&proof.includes("simpa [nextWidth, h17Zero] using h17Width"));
 C("Growing width identities derived with direction explicit",proof.includes("simpa [nextWidth, h16G] using h16Width.symm")&&proof.includes("simpa [nextWidth, h17G] using h17Width.symm"));
 C("N total growth3 versus5 derived",proof.includes("have hN17 : N = Q17+3 := by omega")&&proof.includes("have hN17 : N = Q17+5 := by omega"));
 C("Full nine clocks retain exact seven-clock suffix",input.actual.suffix.includes("[0,0,1,0,0,0,0,1,1]")&&input.actual.suffix.includes("[1,1,1,0,0,0,0,1,1]")&&proof.includes("rw [h17Zero, h16Zero, hClock]")&&proof.includes("rw [h17G, h16G, hClock]"));
 C("Whole current actual precursor witnesses returned",proof.includes("q16, Q16, h16, hQ16, h16Width, h16U")&&proof.includes("q17, Q17, h17, hQ17, h17Width, h1716, hTriples"));
 for(const[k,s]of Object.entries({genericSource:built.genericSource,genericAudit:built.genericAudit,actualSource:built.actualSource,actualAudit:built.actualAudit})){
  C("Exact current output "+k,eq(H.textPin(s),input.expected[k]),input.expected[k]);
  C("Balanced delimiters "+k,U.balanced(s));
  C("No admission or unsafe/native tactic "+k,!/\b(sorry|admit|axiom|native_decide|unsafe|by_contra)\b/.test(s));
 }
 C("All actual imported finite tables expanded",!/\b(sixPairs|fiveTriples|fiveQuadruples|forkSources|twelvePrefixes|thirteenPairs|twentyTriples|cutRoots)\b/.test(built.actualAudit));
 C("Resources remain exactly4M/100000",["genericSource","actualSource"].every(k=>U.count(built[k],"set_option maxHeartbeats 4000000")===1&&U.count(built[k],"set_option maxRecDepth 100000")===1));
 C("No persistent or full-integer realization claim",input.scope.no_actual_integer_realization_claim===true&&input.scope.no_persistent_cycle_claim===true);
 return{generic:U.signature(built.genericSource,input.generic.endpoint),actual:a};
}
return function checkThirdClock(input,built,parentAuthorRaw,sixPeerRaw,WPeerRaw){
 const checks=[],findings=[],J=x=>JSON.stringify(x),eq=(a,b)=>J(a)===J(b),key=w=>w.join(","),sort=a=>a.map(w=>J(w)).sort();
 function C(name,passed,evidence){const row={name,passed:!!passed,...(evidence===undefined?{}:{evidence})};checks.push(row);if(!passed){const e=Error("Author check failed: "+name);e.partial_checks=checks;throw e;}}
 const certificate=clockFiniteChecks(input,built,C,eq,key,sort),sigs=clockActualChecks(input,built,C,eq);
 for(const[m,s]of Object.entries(input.accepted_api_sources))C("Whole accepted source authority "+m,eq(H.textPin(s.text),s.pin),s.pin);
 C("Whole copied six-rank source authority",eq(H.textPin(input.six_rank_supplier_source),input.authorities.six_rank_supplier_source));
 for(const[k,md,sig,aud]of [["generic",built.genericMetadata,sigs.generic,built.genericAudit],["actual",built.actualMetadata,sigs.actual,built.actualAudit]]){
  C("Exactly one public endpoint "+k,[...built[k+"Source"].matchAll(/^theorem /gm)].length===1&&U.count(aud,"\nexample")===1);
  C("Full public type and header metadata "+k,md.endpoints[0].complete_public_header===sig.header&&md.endpoints[0].source_type===sig.source_type);
  C("Every argument bound explicitly "+k,eq(md.endpoints[0].argument_names,sig.names)&&md.endpoints[0].argument_count===sig.names.length);
  C("Literal full imported example metadata "+k,md.endpoints[0].definition_expanded_imported_example===aud.slice(aud.indexOf("example"),aud.indexOf("\n#print")).trimEnd()+"\n");
  C("Source and audit pins in metadata "+k,eq(md.source,H.textPin(built[k+"Source"]))&&eq(md.audit,H.textPin(aud)));
  C("Source-only status "+k,md.status==="SOURCE_ONLY_UNCOMPILED"&&md.full_endpoint_count===1&&md.scope.native_executions===0);
 }
 C("Generic sole rank-supplier import",eq(built.genericMetadata.literal_imports,["P196.Direct196Nongrowth.OlderThirdSixPrefixHistoryCuts"]));
 C("Exact two actual imports",eq(built.actualMetadata.literal_imports,["P196.Direct196Nongrowth.ActualElevenOlderThirdGrowingEarlierChain","P196.Direct196Nongrowth.OlderThirdGrowingClockCuts"]));
 const par=JSON.parse(parentAuthorRaw),peer=JSON.parse(sixPeerRaw),wp=JSON.parse(WPeerRaw),ppin=x=>Object.fromEntries(["bytes","sha256","git_blob"].map(k=>[k,x[k]]));
 C("Parent627+22 full raw author report bound",eq(H.textPin(parentAuthorRaw),input.authorities.parent_author_report)&&par.checks_passed===627&&par.findings_count===22);
 C("Parent source and audit exact",eq(H.textPin(input.parent_source),input.authorities.parent_source)&&eq(H.textPin(input.parent_audit),input.authorities.parent_audit));
 C("Parent endpoint metadata exact",eq(input.parent_metadata.source,H.textPin(input.parent_source))&&eq(input.parent_metadata.audit,H.textPin(input.parent_audit)));
 C("Parent pending independent/native status retained",input.authorities.parent_status==="SOURCE_ONLY_AUTHOR_627_PLUS_22_INDEPENDENT_AND_NATIVE_PENDING");
 C("Six-rank independent1766+25 bound",eq(H.textPin(sixPeerRaw),ppin(input.authorities.six_rank_supplier_review))&&peer.passed===1766&&peer.failed===0&&peer.findings_count===25);
 C("W predecessor independent1048+19 bound",eq(H.textPin(WPeerRaw),ppin(input.authorities.preceding_W_supplier_independent))&&wp.passed===1048&&wp.failed===0&&wp.findings_count===19);
 C("Current output scope is only2 modules/full2",input.scope.current_new_modules===2&&input.scope.full_endpoints===2&&eq(input.scope.public_arguments,[8,24]));
 C("All prohibited action counters stay zero",input.scope.native_executions===0&&input.scope.provider_original_reads===0&&input.scope.refs_changed===0);
 C("Both F5 and free M-back6 explicit",input.scope.preserves_both_F5===true&&input.scope.M_back6==="unassigned");
 C("Other four nongrowing histories remain Root scope",input.scope.Root_nongrowing_W_scope.includes("separate"));
 C("Exploratory cutoff is not used as proof",input.exploration_qualification.five_prefix_study.cutoff===true&&input.exploration_qualification.five_prefix_study.roots.every(r=>r.rank===null)&&input.exploration_qualification.use.includes("Only exact closed"));
 const fs=[
 "All original24 caller arguments and the whole3968 mathematical conclusion remain unchanged as the first conjunct.",
 "The same J/K/M/S/V/W/X/Y/Z/U witnesses are retained; only the existing conclusion-side M1=2 branch is strengthened.",
 "Both F5 alternatives and unassigned M-back6 remain in the exact inherited records.",
 "The new generic endpoint excludes33 fixed six-prefix roots after numeric time7, under only positivity/canonical/width6 assumptions.",
 "The certificate has133 complete inverse nodes and105 edges; every edge stays inside and strictly lowers rank at most7.",
 "All inverse rows are checked against a separately coded carry-state algorithm; no predecessor clock is selected silently.",
 "All133 width-six boundary cases conflict with actual column-sum symmetry, supporting the copied numeric-rank induction.",
 "The three private six-width/rank proof bodies are literal copies from the reviewed671d supplier.",
 "The actual predecessor helper is copied literally from source-only3968 and continues to use accepted canonical and complete inverse APIs.",
 "Current L>=17 gives t>=27; U width>=10 and the earlier widths>=9,>=8 follow internally.",
 "The two new actual witnesses are at t-16 and t-17, with explicit index normalization and complete pointwise nextColumns edges.",
 "The32 immediate possibilities reduce by19 complete finite cuts to13 correlated U/q16 pairs.",
 "Twelve immediate pairs have a unique nongrowing exterior5 predecessor and then one nongrowing exterior2 predecessor.",
 "The sole exceptional immediate pair is U=[10,2,3,6,13,10], q16=[9,12,9,15,16,12].",
 "The exceptional row's14 excluded predecessors leave eight correlated exterior18 predecessors.",
 "The20 complete triples yield equal incoming clocks; no mixed growing/nongrowing alternative survives.",
 "The new small analytic helper derives growth from actual outer9 and next outer10 using the public no-overflow column equation and bounded carries.",
 "The actual nine-edge clocks are [0,0,1,0,0,0,0,1,1] or [1,1,1,0,0,0,0,1,1].",
 "Actual width equations give N=Q17+3 or N=Q17+5; these are consequences, not new caller premises.",
 "Both literal imported audits expand every new table and preserve the complete prior expanded audit.",
 "The separate bounded five-prefix study did not close any current root and found no cycle; no viability or persistence assertion is made.",
 "This is an earlier-history constraint, not a complete integer realization or global growing-family exclusion.",
 "The3968 parent author627+22 status is distinct from genuine W1048+19 and six-rank1766+25 independent reviews.",
 "All work is cloud DATA/source author validation. No Lean/native, host, provider-original, controller, ref or admission action occurred."
 ];
 fs.forEach((text,i)=>findings.push({id:i+1,text}));
 return{schema:"p196-third-growing-clock-author-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks_passed:checks.length,findings_count:findings.length,checks,findings,sources:{generic:H.textPin(built.genericSource),actual:H.textPin(built.actualSource)},audits:{generic:H.textPin(built.genericAudit),actual:H.textPin(built.actualAudit)},full_endpoint_count:2,public_arguments:[8,24],certificate,authorities:input.authorities,scope:input.scope,exploration_qualification:input.exploration_qualification,declared_limits:{maxHeartbeats:4000000,maxRecDepth:100000}};
};
