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

function growingFiniteChecks(input,built,C,eq,key,sort){
 const port=new Function(input.inverse_program)(),code=w=>w.reduce((n,d)=>19*n+d,1),rows=input.rank_nodes.slice().sort((a,b)=>code(a.word)-code(b.word)),by=new Map(rows.map(r=>[key(r.word),r]));
 C("Growing-chain input schema",input.schema==="p196-third-growing-earlier-chain-build-input-v1");
 C("Exact79-node22-root fixed certificate",rows.length===79&&by.size===79&&input.cut_roots.length===22);
 for(const[m,s]of Object.entries(input.accepted_api_sources))C("Supplied original source pin "+m,eq(H.textPin(s.text),s.pin),s.pin);
 C("Exact six-prefix copied supplier source",eq(H.textPin(input.six_rank_supplier_source),input.authorities.six_rank_supplier_source));
 function tree(a){if(!a.length)return null;const i=Math.floor(a.length/2);return{r:a[i],l:tree(a.slice(0,i)),h:tree(a.slice(i+1))};}
 const tr=tree(rows);function lookup(t,w){if(!t)return null;const a=code(w),b=code(t.r.word);return a<b?lookup(t.l,w):b<a?lookup(t.h,w):eq(w,t.r.word)?t.r.rank:null;}
 let edges=0;
 for(let j=0;j<rows.length;j++){
  const r=rows[j],ps=port.prefixPredecessors(r.word);edges+=ps.length;
  C("Whole complete incoming row "+j,eq(ps,r.predecessors),{word:r.word,rank:r.rank,predecessors:ps});
  C("Separate iterative carry-state crosscheck "+j,eq(sort(ps),sort(independentInverse(r.word))));
  C("Every edge stays inside and decreases rank "+j,ps.every(w=>by.has(key(w))&&by.get(key(w)).rank<r.rank));
  C("Actual six-width reflection conflict "+j,r.word.length===6&&(r.word[0]!==r.word[5]||r.word[1]!==r.word[4]||r.word[2]!==r.word[3]));
  C("Exact full-word lookup "+j,lookup(tr,r.word)===r.rank);
  C("Separate literal kernel proof "+j,U.decl(built.genericSource,"checked_node_"+j)===`private theorem checked_node_${j} :
    checkRow rankTree SevenColumn.prefixPredecessors ${JSON.stringify(r.word)} ${r.rank} = true := by
  decide
`);
 }
 C("Exact57 edges and maximum rank3",edges===57&&Math.max(...rows.map(r=>r.rank))===3);
 input.cut_roots.forEach((w,j)=>C("Initial full-word rank bound "+j,lookup(tr,w)!==null&&lookup(tr,w)<=3,{word:w,rank:lookup(tr,w)}));
 for(const n of ["sixWidthConflict","conflict_width_seven","numeric_six_time_le_rank"]){
  const prior=U.decl(input.six_rank_supplier_source,n),current=U.decl(built.genericSource,n);
  C("Literal entire private supplier "+n,prior===current);
  C("Private copy fragment pin "+n,eq(H.textPin(current),input.copy_provenance[n]));
 }
 const gs=U.signature(built.genericSource,input.generic.endpoint);
 C("Public generic exact8 domain",eq(gs.names,["n","t","hn","ht","d","L","hd","hL"])&&gs.binderText.includes("(ht : 4 ≤ t)")&&gs.binderText.includes("(hL : 6 ≤ L)"));
 C("Public generic exact fixed22 cut conclusion",gs.returnType==="wordPrefix (columnSum d L) 6 ∉ cutRoots"&&U.decl(built.genericSource,"cutRoots").includes(":= "+JSON.stringify(input.cut_roots)));
 C("Generic uses all checked initial roots",U.decl(built.genericSource,"checked_initials").includes("cutRoots.all (fun w => checkInitial rankTree 3 w)"));
 C("Numeric proof uses actual rank transport once",U.count(U.decl(built.genericSource,input.generic.endpoint),"numeric_six_time_le_rank")===1);
 const cut=new Set(input.cut_roots.map(key)),w0=[9,6,5,18,4,4],x=[4,13,2,9,2,2],y=[2,6,11,9,0,11],z=[1,3,5,9,10,5];
 C("Whole retained five quadruples",input.retained_quadruples.length===5);
 C("Exact growing W projection from parent",input.retained_quadruples.every(p=>p[0][1]!==2||eq(p[3],w0)));
 C("Exact unique X predecessor",eq(port.prefixPredecessors(w0),[x]));
 const yps=port.prefixPredecessors(x),zps=port.prefixPredecessors(y),ups=port.prefixPredecessors(z);
 C("Both Y options retained before cut",eq(yps,[[2,6,11,4,1,1],y]));
 C("Both Z options retained before cut",eq(zps,[z,[1,3,5,14,9,15]]));
 C("Unique Y after complete rank1 cut",eq(yps.filter(w=>!cut.has(key(w))),[y]));
 C("Unique Z after complete rank0 cut",eq(zps.filter(w=>!cut.has(key(w))),[z]));
 C("All32 last predecessors are complete",ups.length===32&&eq(ups,input.chain[3].predecessors)&&eq(sort(ups),sort(independentInverse(z))));
 C("Exactly20 last options cut and12 retained",ups.filter(w=>cut.has(key(w))).length===20&&input.twelve_prefixes.length===12);
 C("Exact12 survivors after fixed cuts",eq(ups.filter(w=>!cut.has(key(w))),input.twelve_prefixes),input.twelve_prefixes);
 C("Every last survivor has outer10/second2",input.twelve_prefixes.every(w=>w[0]===10&&w[1]===2));
 C("Full12 correlated product shape",eq(input.twelve_prefixes, [3,12].flatMap(a=>[[6,13],[15,4],[15,13]].flatMap(([b,c])=>[1,10].map(d=>[10,2,a,b,c,d])))));
 C("Return is not a repeated full M six-prefix",input.twelve_prefixes.every(w=>w[2]!==8));
 C("All three intermediate exteriors are small",x[0]===4&&y[0]===2&&z[0]===1);
 C("Canonical helper has no scalar or rank census",!/\b(interval_cases|fin_cases|native_decide)\b/.test(input.actual.canonical_helper));
 const f=input.accepted_api_sources["P196.Foundations.LychrelDigitSums"].text;
 for(const name of ["outer_small_no_overflow","outer_large_overflow","representation_next","canonical_exists"]){const d=U.decl(f,name);C("Exact used Foundation public declaration "+name,d.startsWith("theorem "+name),H.textPin(d));}
 const lg=U.decl(f,"outer_large_overflow"),at=f.indexOf(lg.trimEnd());
 C("Large exterior namespace is OverflowNormalizationNine",at>=0&&f.lastIndexOf("namespace OverflowNormalizationNine",at)>f.lastIndexOf("end OverflowNormalizationNine",at));
 C("Correct three small and one large actual clock calls",U.count(input.actual.proof,"NormalizationBridge.outer_small_no_overflow")===3&&U.count(input.actual.proof,"OverflowNormalizationNine.outer_large_overflow")===1);
 C("Exploratory frontier remains explicitly incomplete",input.exploration_qualification.cutoff===true&&input.exploration_qualification.root_rank===null&&input.scope.persistent_cycle_claim===false);
 return{nodes:79,edges,maximum_rank:3,cut_roots:input.cut_roots,unique_intermediate:[x,y,z],earliest_prefixes:input.twelve_prefixes};
}
function growingActualChecks(input,built,C,eq){
 const a=U.signature(built.actualSource,input.actual.endpoint),p=U.signature(input.parent_source,"actual196_older_third_nongrowing_predecessor");
 const old=input.accepted_api_sources["P196.Direct196Nongrowth.ActualElevenOlderIncomingForks"].text,om=/^theorem ([A-Za-z0-9_']+)/m.exec(old),o=U.signature(old,om[1]);
 C("All original24 public caller binders literal",a.names.length===24&&a.binderText===p.binderText&&a.binderText===o.binderText);
 C("Whole immediate parent conclusion retained",a.returnType.startsWith("("+p.returnType+") ∧\n"));
 function asig(s,n){const t=s.replace(/^example\b/m,"theorem "+n);return U.signature(t.slice(0,t.lastIndexOf(":="))+" := by\n skip\n",n);}
 const pa=asig(input.parent_audit,"pa"),aa=asig(built.actualAudit,"aa");
 C("Whole literal expanded parent audit retained",aa.returnType.startsWith("("+pa.returnType+") ∧\n")&&aa.binderText===a.binderText);
 const marker="              ∃ (w : Nat → Nat) (Q : Nat),\n",at=input.parent_extra.indexOf(marker)+marker.length,oldW=input.parent_extra.slice(at,-1).trim();
 C("All SAME J/K/M/S/V record bytes retained",built.extra.startsWith(input.parent_extra.slice(0,at)));
 C("Exact entire SAME W record retained",built.retained_W_record===oldW&&built.extra.includes("("+oldW+") ∧\n"));
 C("Original r6/current-six/third guard remains conclusion-side",built.extra.startsWith("    (r = 6 → columnSum d L 5 = 14 →\n      wordPrefix (columnSum c C) 5 = [4,14,2,16,8] →"));
 C("Only new conditional is existing M1=2",input.actual.suffix.startsWith("(columnSum m N 1 = 2 →")&&!a.binderText.includes("columnSum m N 1"));
 C("Four other M/S/V/W histories remain in parent",input.retained_quadruples.filter(q=>q[0][1]===11).length===4&&input.actual.proof.includes("intro hM2"));
 C("Both original F5 cases remain",built.extra.includes("columnSum f U 5 = 6")&&built.extra.includes("columnSum f U 5 = 15"));
 C("No assignment to M-back6",!built.extra.includes("backCarry (columnSum m N) N 6"));
 const proof=input.actual.proof,helper=input.actual.canonical_helper;
 C("Exact parent called once with all24 original arguments",U.count(proof,"ActualElevenOlderThirdNongrowingPredecessor.actual196_older_third_nongrowing_predecessor")===1&&proof.includes("t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent"));
 C("Parent records projected without reselection",!proof.includes("canonical_exists")&&proof.includes("w, Q, hWRecord, ?_⟩"));
 const hs=U.signature(built.actualSource,"canonical_previous_six");
 C("New private canonical helper has exact six arguments",eq(hs.names,["jtime","d","L","ht","hd","hL"]));
 C("Canonical helper keeps actual time and room hypotheses",hs.binderText.includes("(ht : 0 < jtime)")&&hs.binderText.includes("(hL : 7 ≤ L)")&&hs.returnType.includes("Canonical (orbit 196 (jtime-1)) e E ∧ 6 ≤ E"));
 C("Canonical helper gives whole actual edge and six-prefix membership",hs.returnType.includes("nextWidth (columnSum e E) E = L")&&hs.returnType.includes("∀ i, i < L → nextColumns (columnSum e E) E i = columnSum d L i")&&hs.returnType.includes("SevenColumn.prefixPredecessors (wordPrefix (columnSum d L) 6)"));
 C("Canonical helper selects exactly the actual predecessor",U.count(helper,"canonical_exists")===1&&helper.includes("canonical_exists (orbit 196 (jtime-1))"));
 C("Canonical time normalization explicit",helper.includes("rw [show jtime-1+1 = jtime by omega]"));
 C("Actual source representation and canonical agreement reused",helper.includes("representation_next")&&helper.includes("DecimalPrefixObstruction.canonical_columns_agree"));
 C("Predecessor minimum width derived internally",helper.includes("have hE6 : 6 ≤ E")&&helper.includes("unfold nextWidth at hWidth"));
 C("Full pointwise edge from actual canonical columns",helper.includes("(hrep i (by omega)).symm.trans (hcols i (by omega))"));
 C("Six full prefix projections use proved room",[0,1,2,3,4,5].every(n=>helper.includes("hED "+n+" (by omega)")));
 C("Exact accepted complete inverse applied to actual row",helper.includes("actual_mem_prefixPredecessors (columnSum e E) E 6")&&helper.includes("simpa only [hPrefix] using hAt"));
 const calls=[["11","w","Q","hw","12"],["12","x","X","hx","13"],["13","y","Y","hy","14"],["14","z","Z","hz","15"]];
 for(const[k,d,L,h,next]of calls){
  C("SAME canonical predecessor helper call t-"+k,proof.includes("canonical_previous_six (t-"+k+") "+d+" "+L+" (by omega) "+h+" (by omega)"));
  C("Explicit index rewrite to t-"+next,proof.includes("rw [show t-"+k+"-1 = t-"+next+" by omega]"));
 }
 C("Current width gives t27 without new hypothesis",proof.includes("numeric196_width_bounds t")&&proof.includes("have ht27 : 27 ≤ t := by omega")&&2*17-7===27);
 C("All three actual cut times exceed rank3",27-15>3&&[13,14,15].every(k=>proof.includes("196 (t-"+k+") (by decide) (by omega)")));
 C("Typed exact M guards exclude opposite branch",U.count(proof,"(by decide : (2 : Nat) ≠ 11) (hM2.symm.trans hM11)")===2);
 C("Existing V clock and N=R+2 projected explicitly",proof.includes("obtain ⟨_, _, hVG, _hPR, hNR⟩ := hGrow")&&proof.includes("have hNR : N = R+2 := hVG_NR.2"));
 C("Existing S growth projected from SAME parent record",proof.includes("rcases hSRecord.2.2 with hGrow | hNoGrow")&&proof.includes("exact hGrow.2.1"));
 C("Actual W prefix selected only from exact correlated parent rows",proof.includes("List.all_eq_true.mp growing_W_prefix")&&proof.includes("wordPrefix (columnSum w Q) 6 = [9,6,5,18,4,4]) at hWAt"));
 for(const[n,pref,target]of [["X","hWP","x_predecessors"],["Y","hXP","y_predecessors"],["Z","hYP","z_predecessors"],["U","hZP","u_predecessors"]]){
  C("Next complete inverse normalized by actual previous prefix "+n,proof.includes("rw ["+pref+"] at h"+n+"Pred"));
  C("Complete checked table applied "+n,proof.includes("List.all_eq_true.mp "+target));
 }
 C("Three small exteriors derived by typed actual prefix projection",U.count(proof,"congrArg (fun xs : List Nat => xs[0]!)")===3&&proof.includes("change columnSum x X 0 = 4")&&proof.includes("change columnSum y Y 0 = 2")&&proof.includes("change columnSum z Z 0 = 1"));
 C("Actual oldest exterior ten projected from all twelve rows",proof.includes("List.all_eq_true.mp twelve_prefix_outer")&&proof.includes("change columnSum u U0 0 = 10 at huAt"));
 C("Three nongrowth widths use actual nextWidth",proof.includes("simpa [nextWidth, hXZero] using hXWidth")&&proof.includes("simpa [nextWidth, hYZero] using hYWidth")&&proof.includes("simpa [nextWidth, hZZero] using hZWidth"));
 C("Oldest growing width normalized explicitly",proof.includes("have hZU : Z = U0+1 := by simpa [nextWidth, hUG] using hUWidth.symm"));
 C("Total width growth three retained",proof.includes("have hNU : N = U0+3 := by omega")&&input.actual.suffix.includes("Z = U0+1 ∧ N = U0+3"));
 const clock="[1,0,0,0,0,1,1]";
 C("Seven-edge actual clock is exact in type and proof",input.actual.suffix.endsWith("= "+clock+")")&&proof.includes("= "+clock+" := by")&&proof.includes("rw [hUG, hZZero, hYZero, hXZero, hWZero, hVG_NR.1, hSG]"));
 C("All four actual canonical witnesses returned",proof.includes("x, X, hx, hXQ, hXP, hXZero, hXW")&&proof.includes("y, Y, hy, hYXWidth, hYP, hYZero, hYX")&&proof.includes("z, Z, hz, hZYWidth, hZP, hZZero, hZY")&&proof.includes("u, U0, hu, hZU, hNU, hUP, hUG, hUZ, hClock"));
 C("Coarse outer return explicitly qualified",input.scope.outer_pair_return_only===true&&input.scope.persistent_cycle_claim===false&&input.scope.full_word_realizability_claim===false);
 for(const[k,s]of Object.entries({genericSource:built.genericSource,genericAudit:built.genericAudit,actualSource:built.actualSource,actualAudit:built.actualAudit})){
  C("Whole current pin "+k,eq(H.textPin(s),input.expected[k]),input.expected[k]);
  C("Balanced source/audit delimiters "+k,U.balanced(s));
  C("No admissions, unsafe or native tactic "+k,!/\b(sorry|admit|axiom|native_decide|unsafe|by_contra)\b/.test(s));
 }
 C("Full actual audit expands all tables",!/\b(sixPairs|fiveTriples|fiveQuadruples|forkSources|twelvePrefixes|cutRoots)\b/.test(built.actualAudit));
 C("Generic audit expands all22 cut roots",built.genericAudit.includes(JSON.stringify(input.cut_roots))&&!built.genericAudit.includes("∉ cutRoots"));
 C("Declared resources unchanged",["genericSource","actualSource"].every(k=>U.count(built[k],"set_option maxHeartbeats 4000000")===1&&U.count(built[k],"set_option maxRecDepth 100000")===1));
 return{generic:U.signature(built.genericSource,input.generic.endpoint),actual:a};
}
return function checkThirdGrowing(input,built,parentAuthorRaw,sixPeerRaw){
 const checks=[],findings=[],J=x=>JSON.stringify(x),eq=(a,b)=>J(a)===J(b),key=w=>w.join(","),sort=a=>a.map(J).sort();
 function C(name,passed,evidence){if(!passed)throw Error("Author check failed: "+name);checks.push({name,passed:true,...(evidence===undefined?{}:{evidence})});}
 const certificate=growingFiniteChecks(input,built,C,eq,key,sort),sigs=growingActualChecks(input,built,C,eq);
 for(const[k,md,sig,aud]of [["generic",built.genericMetadata,sigs.generic,built.genericAudit],["actual",built.actualMetadata,sigs.actual,built.actualAudit]]){
  C("One public endpoint and one full audit "+k,Array.from(built[k+"Source"].matchAll(/^theorem /gm)).length===1&&U.count(aud,"\nexample")===1);
  C("Complete public header and type metadata "+k,md.endpoints[0].complete_public_header===sig.header&&md.endpoints[0].source_type===sig.source_type);
  C("Every public argument named "+k,eq(md.endpoints[0].argument_names,sig.names)&&md.endpoints[0].argument_count===sig.names.length);
  C("Exact full imported example metadata "+k,md.endpoints[0].definition_expanded_imported_example===aud.slice(aud.indexOf("example"),aud.indexOf("\n#print")).trimEnd()+"\n");
  C("Exact source/audit metadata pins "+k,eq(md.source,H.textPin(built[k+"Source"]))&&eq(md.audit,H.textPin(aud)));
  C("Source-only status explicit "+k,md.status==="SOURCE_ONLY_UNCOMPILED"&&md.full_endpoint_count===1&&md.scope.native===0);
 }
 C("Generic sole reviewed rank-supplier import",eq(built.genericMetadata.literal_imports,["P196.Direct196Nongrowth.OlderThirdSixPrefixHistoryCuts"]));
 C("Actual complete parent and exact new cut imports",eq(built.actualMetadata.literal_imports,["P196.Direct196Nongrowth.ActualElevenOlderThirdNongrowingPredecessor","P196.Direct196Nongrowth.OlderThirdGrowingEarlierCuts"]));
 const par=JSON.parse(parentAuthorRaw),peer=JSON.parse(sixPeerRaw);
 C("Parent322+21 raw author report bound",eq(H.textPin(parentAuthorRaw),input.authorities.parent_author_report)&&par.checks_passed===322&&par.findings_count===21);
 C("Parent source and audit exact",eq(H.textPin(input.parent_source),input.authorities.parent_source)&&eq(H.textPin(input.parent_audit),input.authorities.parent_audit));
 C("Parent original metadata retained",eq(input.parent_metadata.source,H.textPin(input.parent_source))&&eq(input.parent_metadata.audit,H.textPin(input.parent_audit)));
 C("Parent independent/native pending honest",input.authorities.parent_status==="SOURCE_ONLY_AUTHOR_322_PLUS_21_INDEPENDENT_AND_NATIVE_PENDING");
 const ppin=Object.fromEntries(["bytes","sha256","git_blob"].map(k=>[k,input.authorities.six_rank_supplier_review[k]]));
 C("Separate six-rank peer1766+25 bound",eq(H.textPin(sixPeerRaw),ppin)&&peer.passed===1766&&peer.failed===0&&peer.findings_count===25);
 C("All execution/mutation counters zero",["host","native","provider_original","controller","refs"].every(k=>input.scope[k]===0));
 const fs=[
 "All original24 caller binders and the complete immediate predecessor conclusion remain literal.",
 "The SAME J/K/M/S/V/W witnesses and every parent alternative remain; the added chain is guarded only by existing M1=2 on the conclusion side.",
 "The complete inverse yields unique X=[4,13,2,9,2,2] from the retained W=[9,6,5,18,4,4].",
 "A rank1 cut removes the other Y option, leaving SAME Y=[2,6,11,9,0,11].",
 "A rank0 cut removes the other Z option, leaving SAME Z=[1,3,5,9,10,5].",
 "All32 complete predecessors of Z are retained before twenty complete rank<=3 obstructions.",
 "The22 total excluded roots form one complete79-node57-edge certificate; every incoming edge and width-six conflict is checked.",
 "The accepted inverse is crosschecked by a separately coded carry-state implementation; no incoming clock or terminal carry is dropped.",
 "The private six-width and numeric rank proofs are exact copies from the independently reviewed six-prefix supplier.",
 "The new private canonical predecessor helper is a direct numeric/canonical transport proof with explicit positive time and derived predecessor room.",
 "Current L>=17 supplies t>=27; all actual predecessor times t-13/t-14/t-15 exceed rank3 without extra public hypotheses.",
 "The SAME X/Y/Z rows are nongrowing because their actual exterior coefficients are4/2/1.",
 "All twelve remaining oldest prefixes have exterior10, hence the SAME U at t-15 is growing by the exact Foundation theorem.",
 "The retained V and S growing clocks give the actual seven-edge sequence [1,0,0,0,0,1,1].",
 "Actual nextWidth equalities give N=U0+3, rather than an assumed width schedule.",
 "The oldest prefix returns only the outer pair[10,2]; its third coefficient3or12 differs from current Mthird8.",
 "No persistent cycle, complete digit realization or global third-family exclusion is claimed.",
 "Both F5 cases and unassigned M-back6 remain intact.",
 "The generic and actual imported audits expand all new finite tables and retain the whole prior literal audit.",
 "The bounded exploration had a cutoff and unresolved nodes; only the complete extracted79-node certificate is used in Lean.",
 "The parent322+21 author DATA result is distinct from the separate1766+25 independent six-rank supplier review.",
 "All checks here are cloud DATA/source checks; no Lean/native, host, provider-original, controller, ref or admission action."
 ];
 fs.forEach((text,i)=>findings.push({id:i+1,text}));
 return{schema:"p196-third-growing-earlier-chain-author-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks_passed:checks.length,findings_count:findings.length,checks,findings,sources:{generic:H.textPin(built.genericSource),actual:H.textPin(built.actualSource)},audits:{generic:H.textPin(built.genericAudit),actual:H.textPin(built.actualAudit)},full_endpoint_count:2,public_arguments:[8,24],certificate,actual_clock:input.scope.actual_seven_edge_clock,authorities:input.authorities,scope:input.scope,exploration_qualification:input.exploration_qualification,declared_limits:{maxHeartbeats:4000000,maxRecDepth:100000}};
};
