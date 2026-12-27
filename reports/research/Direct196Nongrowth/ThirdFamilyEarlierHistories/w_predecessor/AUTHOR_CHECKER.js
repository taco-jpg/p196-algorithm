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

function finiteChecks(input,built,C,eq,key,sort){
 const port=new Function(input.inverse_program)(),code=w=>w.reduce((n,d)=>19*n+d,1);
 const rows=input.rank_nodes.slice().sort((a,b)=>code(a.word)-code(b.word)),by=new Map(rows.map(r=>[key(r.word),r]));
 C("Input schema",input.schema==="p196-third-nongrowing-predecessor-build-input-v1");
 C("Fixed full six-prefix root",eq(input.root,[9,6,5,18,9,3]));
 C("Complete distinct thirty-three-node certificate",rows.length===33&&by.size===33);
 C("Actual coefficient and positive exterior bounds",rows.every(r=>r.word.length===6&&r.word[0]>0&&r.word.every(x=>Number.isInteger(x)&&x>=0&&x<=18)));
 for(const[m,s]of Object.entries(input.accepted_api_sources))C("Whole supplied accepted source "+m,eq(H.textPin(s.text),s.pin),s.pin);
 C("Exact six-rank source authority",eq(H.textPin(input.six_rank_supplier_source),input.authorities.six_rank_supplier_source));
 const invsrc=input.accepted_api_sources["P196.Agent104P620Witness.PrefixInverse"].text;
 for(const n of ["noOverflowPred","overflowTailPred","overflowPred","prefixPredecessors"])C("Original complete inverse definition "+n,invsrc.includes("def "+n+" "));
 C("Inverse terminal carry and positive-exterior guards",input.inverse_program.includes("carry(prev,z)===y")&&input.inverse_program.includes("filter(s=>(s[0]||0)>0)"));
 function tree(a){if(!a.length)return null;const i=Math.floor(a.length/2);return{row:a[i],left:tree(a.slice(0,i)),right:tree(a.slice(i+1))};}
 const tr=tree(rows);
 function lookup(t,w){if(!t)return null;const c=code(w),d=code(t.row.word);return c<d?lookup(t.left,w):d<c?lookup(t.right,w):eq(t.row.word,w)?t.row.rank:null;}
 let edges=0;
 for(let i=0;i<rows.length;i++){
  const r=rows[i],pred=port.prefixPredecessors(r.word);edges+=pred.length;
  C("Whole complete inverse row "+i,eq(pred,r.predecessors),{word:r.word,rank:r.rank,predecessors:pred});
  C("Independent iterative carry-state inverse "+i,eq(sort(pred),sort(independentInverse(r.word))));
  C("Every incoming edge strictly decreases rank "+i,pred.every(w=>by.has(key(w))&&by.get(key(w)).rank<r.rank));
  C("Six-width actual reflection conflict "+i,r.word[0]!==r.word[5]||r.word[1]!==r.word[4]||r.word[2]!==r.word[3]);
  C("Full-word balanced-tree lookup "+i,lookup(tr,r.word)===r.rank);
  C("Literal separate kernel row proof "+i,U.decl(built.genericSource,"checked_node_"+i)===`private theorem checked_node_${i} :
    checkRow rankTree SevenColumn.prefixPredecessors ${JSON.stringify(r.word)} ${r.rank} = true := by
  decide
`);
 }
 C("Root and maximum rank exactly six",lookup(tr,input.root)===6&&Math.max(...rows.map(r=>r.rank))===6);
 C("Entire certificate has thirty-two edges",edges===32);
 for(const n of ["sixWidthConflict","conflict_width_seven","numeric_six_time_le_rank"]){
  const old=U.decl(input.six_rank_supplier_source,n),now=U.decl(built.genericSource,n);
  C("Complete literal reviewed helper copy "+n,old===now,input.copy_provenance[n]);
  C("Copied helper exact pin "+n,eq(H.textPin(old),input.copy_provenance[n]));
 }
 const time=U.decl(built.genericSource,"numeric_six_time_le_rank");
 C("Transport concerns actual numeric canonical orbit",time.includes("(n : Nat) (hn : 0 < n) (t : Nat)")&&time.includes("Canonical (orbit n t) d L"));
 C("Transport derives reflected minimum width",time.includes("conflict_width_seven")&&time.includes("have hW6 : 6 ≤ W"));
 C("Transport uses complete incoming relation",time.includes("actual_mem_prefixPredecessors q W 6")&&time.includes("checkedRows_closed hrows hr hmem"));
 const g=U.signature(built.genericSource,input.generic.endpoint);
 C("Complete generic eight arguments",eq(g.names,["n","t","hn","ht","d","L","hd","hL"]));
 C("Generic fixed-prefix exclusion and time/width domain",g.returnType==="wordPrefix (columnSum d L) 6 ≠ [9,6,5,18,9,3]"&&g.binderText.includes("(ht : 7 ≤ t)")&&g.binderText.includes("(hL : 6 ≤ L)"));
 const gp=U.decl(built.genericSource,input.generic.endpoint);
 C("Generic actual rank contradiction",gp.includes("checkInitial_sound checked_initial")&&gp.includes("rw [← hBad] at hRank")&&gp.includes("rankTree checked_rows checked_widths n hn t d L r hd hL hRank"));
 C("Exactly thirty-three row declarations",Array.from(built.genericSource.matchAll(/^private theorem checked_node_\d+ :/gm)).length===33);
 const lit="["+input.immediate.map(x=>"("+[x.M,x.S,x.V].map(JSON.stringify).join(",")+")").join(",")+"]";
 C("Exact inherited five triples",U.decl(input.parent_source,"fiveTriples").includes(":= "+lit+"\n"));
 const surviving=[];let total=0,removed=0;
 for(let i=0;i<input.immediate.length;i++){
  const x=input.immediate[i],pred=port.prefixPredecessors(x.V);total+=pred.length;
  C("Entire immediate actual predecessor list "+i,eq(pred,x.W),x);
  C("Independent immediate carry-state relation "+i,eq(sort(pred),sort(independentInverse(x.V))));
  for(const w of pred)if(eq(w,input.root))removed++;else surviving.push([x.M,x.S,x.V,w]);
 }
 C("Six complete immediate options and one excluded root",total===6&&removed===1);
 C("Five exact correlated remaining quadruples",eq(surviving,input.quadruples),surviving);
 C("Both history clocks retain all branches",input.quadruples.filter(q=>q[0][1]===2).length===1&&input.quadruples.filter(q=>q[0][1]===11).length===4);
 C("Every resulting exterior falls under exact reused API",input.quadruples.every(q=>(q[2][0]===18&&q[3][0]===9)||q[3][0]===1));
 C("No sixth-prefix alternative silently removed",input.immediate.every(x=>x.W.every(w=>eq(w,input.root)||input.quadruples.some(q=>eq(q,[x.M,x.S,x.V,w])))));
 const qt=U.decl(built.actualSource,"remaining_quadruples"),heads=U.decl(built.actualSource,"predecessor_outer_shapes");
 C("Closed table uses full predecessor of V",qt.includes("SevenColumn.prefixPredecessors p.2.2")&&qt.includes("w ≠ [9,6,5,18,9,3]"));
 C("Closed table keeps four correlated words",qt.includes("(p.1,p.2.1,p.2.2,w) ∈ fiveQuadruples"));
 C("Quadruple exterior projections exact",heads.includes("p.2.2.1[0]! = 18 ∧ p.2.2.2[0]! = 9"));
 return{nodes:33,edges,maximum_rank:6,root:input.root,immediate_W_options:6,final_quadruples:input.quadruples};
}
function actualChecks(input,built,C,eq){
 const a=U.signature(built.actualSource,input.actual.endpoint),p=U.signature(input.parent_source,"actual196_older_third_nine_tail");
 const older=input.accepted_api_sources["P196.Direct196Nongrowth.ActualElevenOlderIncomingForks"].text,om=/^theorem ([A-Za-z0-9_']+)/m.exec(older),o=U.signature(older,om[1]);
 C("Whole original twenty-four public binders exact",a.binderText===p.binderText&&a.binderText===o.binderText&&a.names.length===24);
 C("Entire immediate source parent is first conjunct",a.returnType.startsWith("("+p.returnType+") ∧\n"));
 function auditSig(s,n){const t=s.replace(/^example\b/m,"theorem "+n);return U.signature(t.slice(0,t.lastIndexOf(":="))+" := by\n skip\n",n);}
 const pas=auditSig(input.parent_audit,"parent_audit"),aas=auditSig(built.actualAudit,"current_audit");
 C("Entire expanded imported parent retained",aas.returnType.startsWith("("+pas.returnType+") ∧\n")&&aas.binderText===a.binderText);
 const marker="            ∃ (v : Nat → Nat) (R : Nat),\n",at=input.parent_extra.indexOf(marker)+marker.length,oldV=input.parent_extra.slice(at,-1).trim();
 C("All SAME J/K/M/S record bytes preserved",built.extra.startsWith(input.parent_extra.slice(0,at)));
 C("Whole SAME V record preserved literally",built.retained_V_record===oldV&&built.extra.includes("("+oldV+") ∧\n"));
 C("Original three conclusion-side guards retained",built.extra.startsWith("    (r = 6 → columnSum d L 5 = 14 →\n      wordPrefix (columnSum c C) 5 = [4,14,2,16,8] →")&&!a.binderText.includes("27 ≤ t"));
 C("Both F5 cases retained",built.extra.includes("columnSum f U 5 = 6")&&built.extra.includes("columnSum f U 5 = 15"));
 C("M-back6 remains unassigned",!built.extra.includes("backCarry (columnSum m N) N 6")&&!input.actual.suffix.includes("columnSum f U 5"));
 const pr=input.actual.proof;
 C("Only W is newly selected canonical witness",U.count(pr,"canonical_exists")===1&&pr.includes("canonical_exists (orbit 196 (t-11))"));
 C("No reselection of earlier actual witnesses",!pr.includes("canonical_exists (orbit 196 (t-10))")&&pr.includes("s, P, hSRecord, v, R, hVRecord, ?_⟩"));
 C("Parent applied exactly once with original24 order",U.count(pr,"ActualElevenOlderThirdNineTail.actual196_older_third_nine_tail")===1&&pr.includes("t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent"));
 C("Actual current width supplies t27",pr.includes("numeric196_width_bounds t")&&pr.includes("have ht27 : 27 ≤ t := by omega")&&2*17-7===27);
 C("Rank applies to SAME late W without extra premise",27-11>6&&pr.includes("196 (t-11) (by decide) (by omega) w Q hw (by omega)"));
 C("Explicit arithmetic time-index rewrite",pr.includes("rw [show t-11+1 = t-10 by omega]"));
 C("Canonical representation joins SAME retained V",pr.includes("(step (orbit 196 (t-11))) y v (nextWidth (columnSum w Q) Q) R hy hvStep"));
 C("Actual W width is internally bounded",pr.includes("have hQ10 : 10 ≤ Q")&&pr.includes("unfold nextWidth at hWidth"));
 C("Coefficient transport is actual and pointwise",pr.includes("nextColumns (columnSum w Q) Q i = columnSum v R i")&&pr.includes("(hrep i (by omega)).symm.trans (hcols i (by omega))"));
 C("All six prefix projections use proved room",[0,1,2,3,4,5].every(n=>pr.includes("hWV "+n+" (by omega)")));
 C("Complete predecessor relation uses actual admissibility",pr.includes("actual_mem_prefixPredecessors (columnSum w Q) Q 6\n      hwAdm (by decide) (by omega)")&&pr.includes("simpa only [hPrefix6] using hAt"));
 const f=input.accepted_api_sources["P196.Foundations.LychrelDigitSums"].text,small=U.decl(f,"outer_small_no_overflow"),smallAt=f.indexOf(small.trimEnd());
 C("Exact outer-small Foundation four-argument contract",U.signature(f,"outer_small_no_overflow").names.length===4&&small.includes("(hsmall : q 0 ≤ 8) : carry q L=0"));
 C("Foundation outer-small declaration namespace checked",smallAt>=0&&f.lastIndexOf("namespace NormalizationBridge",smallAt)>f.lastIndexOf("end NormalizationBridge",smallAt));
 C("New use explicitly qualifies NormalizationBridge",pr.includes("NormalizationBridge.outer_small_no_overflow (columnSum w Q) Q hwAdm (by omega)")&&!pr.includes("exact outer_small_no_overflow"));
 const ext=input.accepted_api_sources["P196.Direct196Nongrowth.ActualElevenFifthIncomingClock0111"].text,es=U.signature(ext,"numeric_outer_eighteen_predecessor");
 C("Accepted outer-eighteen exact nine arguments",eq(es.names,["n","b","f","X","U","hb","hf","hU","houter"]));
 C("Exact reused outer-eighteen nongrowth output",es.returnType==="6 ≤ X ∧ U = X ∧ columnSum b X 0 = 9 ∧\n      carry (columnSum b X) X = 0 ∧\n      carry (columnSum b X) (X-1) = 0");
 C("Actual outer-eighteen call uses SAME W/V",pr.includes("(orbit 196 (t-11)) w v Q R hw hvStep (by omega) hLarge.1"));
 C("Conjunction projection selects exact carry-zero field",pr.includes("exact hKnown.2.2.2.1"));
 C("All surviving W alternatives yield actual nongrowth",pr.includes("have hWZero : carry (columnSum w Q) Q = 0")&&pr.includes("rcases hHeads with hLarge | hSmall"));
 C("Width equality follows actual nextWidth and carry zero",pr.includes("have hQR : Q = R := by simpa [nextWidth, hWZero] using hWidth"));
 C("All new fields are returned at SAME W",pr.includes("exact ⟨w, Q, hw, hQR, hWV, hWZero, hQuads⟩"));
 C("Inherited public tables have explicit lexical opens",built.actualSource.includes("open P196.Direct196Nongrowth.ActualElevenOlderThirdSixPrefixHistory")&&built.actualSource.includes("open P196.Direct196Nongrowth.ActualElevenOlderThirdNineTail"));
 for(const[k,s]of Object.entries({genericSource:built.genericSource,genericAudit:built.genericAudit,actualSource:built.actualSource,actualAudit:built.actualAudit})){
  C("Whole expected output pin "+k,eq(H.textPin(s),input.expected[k]),input.expected[k]);
  C("Balanced source/audit delimiters "+k,U.balanced(s));
  C("No proof admission or native tactic "+k,!/\b(sorry|admit|axiom|native_decide|unsafe|by_contra)\b/.test(s));
 }
 C("All audit tables expanded",!/\b(sixPairs|fiveTriples|fiveQuadruples|forkSources|rankTree)\b/.test(built.actualAudit));
 C("Generic literal audit states fixed word exclusion",built.genericAudit.includes("[9,6,5,18,9,3]")&&!built.genericAudit.includes("checkInitial"));
 C("Resource options unchanged",["genericSource","actualSource"].every(k=>U.count(built[k],"set_option maxHeartbeats 4000000")===1&&U.count(built[k],"set_option maxRecDepth 100000")===1));
 return{generic:U.signature(built.genericSource,input.generic.endpoint),actual:a};
}
return function checkThirdNongrowing(input,built,sixPeerRaw,parentAuthorRaw,parentPeerRaw){
 const checks=[],findings=[],J=x=>JSON.stringify(x),eq=(a,b)=>J(a)===J(b),key=w=>w.join(","),sort=a=>a.map(J).sort();
 function C(name,passed,evidence){if(!passed)throw Error("Author check failed: "+name);checks.push({name,passed:true,...(evidence===undefined?{}:{evidence})});}
 const certificate=finiteChecks(input,built,C,eq,key,sort),sigs=actualChecks(input,built,C,eq);
 for(const[k,md,sig,aud]of [["generic",built.genericMetadata,sigs.generic,built.genericAudit],["actual",built.actualMetadata,sigs.actual,built.actualAudit]]){
  C("One public endpoint and complete example "+k,Array.from(built[k+"Source"].matchAll(/^theorem /gm)).length===1&&U.count(aud,"\nexample")===1);
  C("Complete endpoint statement metadata "+k,md.full_endpoint_count===1&&md.endpoints[0].complete_public_header===sig.header&&md.endpoints[0].source_type===sig.source_type);
  C("Every public argument recorded "+k,eq(md.endpoints[0].argument_names,sig.names)&&md.endpoints[0].argument_count===sig.names.length);
  C("Whole expanded imported audit metadata "+k,md.endpoints[0].definition_expanded_imported_example===aud.slice(aud.indexOf("example"),aud.indexOf("\n#print")).trimEnd()+"\n");
  C("Current source/audit metadata matches exact bodies "+k,eq(md.source,H.textPin(built[k+"Source"]))&&eq(md.audit,H.textPin(aud)));
  C("Uncompiled source status explicit "+k,md.status==="SOURCE_ONLY_UNCOMPILED"&&md.scope.native===0);
 }
 C("Generic sole six-prefix supplier import",eq(built.genericMetadata.literal_imports,["P196.Direct196Nongrowth.OlderThirdSixPrefixHistoryCuts"]));
 C("Actual exact whole-parent and new-cut imports",eq(built.actualMetadata.literal_imports,["P196.Direct196Nongrowth.ActualElevenOlderThirdNineTail","P196.Direct196Nongrowth.OlderThirdNongrowingPredecessorCut"]));
 const peer=JSON.parse(sixPeerRaw),author=JSON.parse(parentAuthorRaw),peerPin=Object.fromEntries(["bytes","sha256","git_blob"].map(k=>[k,input.authorities.six_rank_supplier_review[k]]));
 C("Genuine whole six-rank independent report pin",eq(H.textPin(sixPeerRaw),peerPin));
 C("Six-rank1766+25 remains separately qualified",peer.passed===1766&&peer.failed===0&&peer.findings_count===25);
 C("Immediate-parent author report exact pin",eq(H.textPin(parentAuthorRaw),input.authorities.parent_author_report));
 C("Parent1303+23 is author DATA only",author.checks_passed===1303&&author.findings_count===23&&input.authorities.parent_status==="INDEPENDENT_SOURCE_1229_PLUS_25_NATIVE_PENDING");
 C("Parent source and audit untouched",eq(H.textPin(input.parent_source),input.authorities.parent_source)&&eq(H.textPin(input.parent_audit),input.authorities.parent_audit));
 C("Original parent metadata remains exact history",eq(input.parent_metadata.source,H.textPin(input.parent_source))&&eq(input.parent_metadata.audit,H.textPin(input.parent_audit)));
 const parentPeer=JSON.parse(parentPeerRaw),pp=input.authorities.parent_review,ppPin=Object.fromEntries(["bytes","sha256","git_blob"].map(k=>[k,pp[k]]));
 C("Current whole parent peer report pin",eq(H.textPin(parentPeerRaw),ppPin));
 C("Current independent parent1229+25 verdict",parentPeer.passed===1229&&parentPeer.failed===0&&parentPeer.findings_count===25);
 const parentActual=parentPeer.full_endpoint_table.find(x=>x.module==="P196.Direct196Nongrowth.ActualElevenOlderThirdNineTail");
 C("Current peer binds exact immediate parent bodies",!!parentActual&&eq(parentActual.source,H.textPin(input.parent_source))&&eq(parentActual.audit,H.textPin(input.parent_audit)));
 C("Current peer binds whole parent24 type",parentActual.argument_count===24&&parentActual.complete_public_header.trimEnd()===U.signature(input.parent_source,"actual196_older_third_nine_tail").header.trimEnd());
 C("Current peer binds genuine complete parent packet",parentPeer.packet.git_blob===input.authorities.parent_packet.git_blob&&parentPeer.packet.sha256===input.authorities.parent_packet.sha256);
 C("Parent independent source review does not grant native credit",parentPeer.status==="PASS_INDEPENDENT_SOURCE_API_MATHEMATICS_NATIVE_PENDING");
 C("No host/native/provider/controller/ref action",["host","native","provider_original","controller","refs"].every(k=>input.scope[k]===0));
 const fs=[
 "The complete original24 caller and whole immediate parent are retained byte for byte.",
 "The new consequence retains SAME J/K/M/S/V and introduces only the actual canonical W at t-11.",
 "Only the inherited conclusion-side r=6, D5=14 and third H-prefix guards activate the result; no public premise is strengthened.",
 "All six immediate W alternatives across five parent triples are included before the single fixed-word exclusion.",
 "The excluded [9,6,5,18,9,3] has a complete33-node/32-edge inverse certificate with maximum rank6.",
 "Every inverse row is checked against the accepted port and a separately coded iterative carry-state implementation.",
 "Both incoming clocks, positive exterior and growing terminal reflected-carry conditions remain in the full inverse.",
 "Every rank node violates width-six reflection; all three private width/numeric rank bodies are exact reviewed copies.",
 "The rank obstruction applies to the actual numeric orbit and its canonical representative, not merely a free prefix graph.",
 "Current L>=17 internally gives t>=27, so W at t-11 is later than rank6 without a new hypothesis.",
 "Exactly five correlated M/S/V/W quadruples remain, including all four nongrowing-family alternatives.",
 "The growing-family W has exterior9 and target V exterior18; the accepted numeric outer-eighteen API proves W nongrowth.",
 "The other four W prefixes have exterior1; the exact Foundation outer-small API proves W nongrowth.",
 "The new proof explicitly qualifies the Foundation declaration by NormalizationBridge.",
 "Actual nextWidth equality then yields Q=R for the SAME W and V.",
 "All existing V/S clock alternatives, both F5 cases and free M-back6 remain in the retained parent.",
 "The literal imported audit preserves the complete prior expanded type and expands the new five-quadruple table.",
 "The immediate parent now has genuine independent1229+25; its original1303+23 author report and the separate six-rank1766+25 review remain distinct.",
 "The finite certificates and correlated words are necessary restrictions, not full-word realizability or a persistent-cycle claim.",
 "The shared runtime reset was recovered without source/audit changes: all four current bodies match the prior computed pins.",
 "No Lean/native, host, provider-original, controller, ref or admission action is part of this source-only result."
 ];
 fs.forEach((text,i)=>findings.push({id:i+1,text}));
 return{schema:"p196-third-nongrowing-predecessor-author-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks_passed:checks.length,findings_count:findings.length,checks,findings,sources:{generic:H.textPin(built.genericSource),actual:H.textPin(built.actualSource)},audits:{generic:H.textPin(built.genericAudit),actual:H.textPin(built.actualAudit)},full_endpoint_count:2,public_arguments:[8,24],certificate,authorities:input.authorities,declared_limits:{maxHeartbeats:4000000,maxRecDepth:100000},scope:input.scope};
};
