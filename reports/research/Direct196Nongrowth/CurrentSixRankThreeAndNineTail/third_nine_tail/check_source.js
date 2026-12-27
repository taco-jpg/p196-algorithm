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


return function check(input,built,parentReviewRaw) {
 const checks=[],findings=[],key=w=>w.join(","),json=x=>JSON.stringify(x);
 const eq=(a,b)=>json(a)===json(b),sort=a=>a.map(json).sort();
 function C(name,passed,evidence){if(!passed)throw Error("Author check failed: "+name);checks.push({name,passed:true,...(evidence===undefined?{}:{evidence})});}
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
 const port=new Function(input.inverse_program)();
 const byWord=new Map(input.rank_nodes.map(x=>[key(x.word),x]));
 const code=w=>w.reduce((n,a)=>19*n+a,1);
 const rows=input.rank_nodes.slice().sort((a,b)=>code(a.word)-code(b.word));
 C("Input schema",input.schema==="p196-third-nine-tail-build-input-v1");
 C("Exact finite certificate scope",rows.length===189&&input.cut_roots.length===4);
 C("Unique entire rank words",byWord.size===rows.length);
 for(const[m,x]of Object.entries(input.accepted_api_sources)) C("Exact accepted source "+m,eq(H.textPin(x.text),x.pin),x.pin);
 const inverse=input.accepted_api_sources["P196.Agent104P620Witness.PrefixInverse"].text;
 for(const n of ["noOverflowPred","overflowTailPred","overflowPred","prefixPredecessors"])
  C("Accepted inverse definition "+n,inverse.includes("def "+n+" "));
 C("Original growth terminal carry filter",input.inverse_program.includes("carry(prev,z)===y"));
 C("Original positive exterior filter",input.inverse_program.includes("filter(s=>(s[0]||0)>0)"));
 function tree(a){if(!a.length)return null;const i=Math.floor(a.length/2);return{row:a[i],left:tree(a.slice(0,i)),right:tree(a.slice(i+1))};}
 const tr=tree(rows);
 function lookup(t,w){if(!t)return null;const x=code(w),y=code(t.row.word);return x<y?lookup(t.left,w):y<x?lookup(t.right,w):eq(t.row.word,w)?t.row.rank:null;}
 const widthConflict=w=>(w[0]!==w[4]||w[1]!==w[3]||w[2]%2!==0)&&(w[1]!==w[4]||w[2]!==w[3]);
 let edges=0;
 for(let i=0;i<rows.length;i++){
  const r=rows[i],p=port.prefixPredecessors(r.word),other=independentInverse(r.word);edges+=p.length;
  C("Complete inverse row "+i,eq(p,r.predecessors),{word:r.word,rank:r.rank,predecessor_count:p.length});
  C("Independent carry-state inverse "+i,eq(sort(p),sort(other)));
  C("Every incoming edge has strictly smaller rank "+i,p.every(w=>byWord.has(key(w))&&byWord.get(key(w)).rank<r.rank));
  C("Accepted short-width predicate "+i,r.word.length===5&&widthConflict(r.word));
  C("Whole-word rank lookup "+i,lookup(tr,r.word)===r.rank);
  const block=`private theorem checked_node_${i} :
    checkRow rankTree SevenColumn.prefixPredecessors ${JSON.stringify(r.word)} ${r.rank} = true := by
  decide
`;
  C("Exact separate kernel row proof "+i,U.decl(built.genericSource,"checked_node_"+i)===block);
 }
 for(let i=0;i<input.cut_roots.length;i++){
  const r=lookup(tr,input.cut_roots[i]);
  C("Actual-time root bound "+i,r!==null&&r<=9,{word:input.cut_roots[i],rank:r});
 }
 const incomingKey=new Set(input.cut_roots.map(key));
 const preliminary=[];
 let immediate=0;
 for(let i=0;i<input.inherited_six_pairs.length;i++){
  const [m,s]=input.inherited_six_pairs[i],v=port.prefixPredecessors(s);
  immediate+=v.length;
  const saved=input.fixed_inputs.immediate[i];
  C("Same inherited M/S row "+i,eq(saved.M,m)&&eq(saved.S,s));
  C("Complete immediate V relation "+i,eq(saved.R,v),{M:m,S:s,V:v});
  C("Independent immediate V relation "+i,eq(sort(v),sort(independentInverse(s))));
  for(const q of v)if(!incomingKey.has(key(q.slice(0,5))))preliminary.push([m,s,q]);
 }
 C("Fifteen complete immediate predecessors",immediate===15);
 C("Exactly one V per old correlated pair",preliminary.length===6&&input.inherited_six_pairs.every(p=>preliminary.filter(x=>eq(x.slice(0,2),p)).length===1));
 C("Exact six preliminary triples",eq(preliminary,input.preliminary_triples),preliminary);
 const tail=preliminary.filter(t=>t[1][5]===9);
 C("Unique nine-tail candidate",tail.length===1&&eq(tail[0],[[10,2,8,14,15,15],[9,12,5,9,6,9],[18,12,11,16,9,9]]));
 const final=preliminary.filter(t=>t[1][5]!==9);
 C("Exact five final triples",eq(final,input.final_triples),final);
 C("Final growing row retains S5 eighteen",eq(final.filter(t=>t[0][1]===2).map(t=>t[1][5]),[18]));
 C("All four nongrowing paths retained",final.filter(t=>t[0][1]===11).length===4);
 C("Clock exterior values exact",final.every(([m,s,v])=>m[1]===2?s[5]===18&&v[0]===18:m[1]===11&&v[0]===2));
 const low=w=>{const a=[0];for(const x of w)a.push(Math.floor((x+a.at(-1))/10));return a;};
 const vword=tail[0][2],sword=tail[0][1],vlow=low(vword),slow=low(sword);
 C("Literal V low-carry recurrence",eq(vlow,[0,1,1,1,1,1,1]),vlow);
 C("Literal S low-carry recurrence",eq(slow,[0,0,1,0,0,0,0]),slow);
 C("V growing emission at5 cancels all constants",sword[5]+10*vlow[6]===vword[5]+vword[4]+vlow[5]&&vlow[5]===1&&vlow[6]===1);
 C("S growing emission at5 cancels all constants",tail[0][0][5]+10*slow[6]===sword[5]+sword[4]+slow[5]&&slow[5]===0&&slow[6]===0);
 C("Both reflected base coefficients are nine",vword[5]===9&&sword[5]===9);
 const f=input.accepted_api_sources["P196.Foundations.LychrelDigitSums"].text;
 for(const n of ["column_equation","back_column_equation","next_column_overflow_interior","carry_bounded","backCarry_bounded","output_bounded","canonical_admissible","representation_next"]){
  const d=U.decl(f,n);C("Exact used Foundation API present "+n,d.startsWith("theorem "+n),H.textPin(d));
 }
 const e=U.decl(f,"next_column_overflow_interior");
 C("Delayed growth uses predecessor coefficient",e.includes("q i + q (i - 1) + carry q i + carry q (L - i)"));
 C("Reflected growth index is L-i+1",e.includes("carry q (L - i + 1)"));
 const ge=U.decl(built.actualSource,"growing_equation");
 C("Growth index normalization explicit",ge.includes("have hindex : L-i+1 = L-(i-1) := by omega")&&ge.includes("simpa only [backCarry, hindex] using he"));
 const ns=U.decl(built.actualSource,"nine_tail_step");
 for(const s of ["hPrev : v (i-1) = 9","hLow : carry v i = 1","hBackPrev : backCarry v R (i-1) = 0","hBack : backCarry v R i = 0","hSBack : backCarry s P i = 0","hVS : nextColumns v R i = s i","hiR : i < R","hiP : i < P"])
  C("Nine-tail actual step hypothesis "+s,ns.includes(s));
 for(const s of ["hVSmall : v i ≤ 9","hSSmall : s i ≤ 9","hNextLow : carry v (i+1) = 1","hV9 : v i = 9","hS9 : s i = 9","hVNextBack : backCarry v R (i+1) = 0","hSNextBack : backCarry s P (i+1) = 0","hVBO : backOutput v R i ≤ 9","hSBO : backOutput s P i ≤ 9"])
  C("Nine-tail explicit bounded deduction "+s,ns.includes(s));
 C("Nine-tail next-low equation uses actual column",ns.includes("column_equation v i")&&ns.includes("growing_equation v R i hv hG hi0 hiR"));
 C("Nine-tail outgoing back bounds use actual symmetry",ns.includes("back_column_equation v R i hv.2.2.2.1 hiR")&&ns.includes("back_column_equation s P i hs.2.2.2.1 hiP"));
 const nt=U.decl(built.actualSource,"growing_nine_tail_impossible");
 for(const s of ["have hChain : ∀ d, 6+d < R","induction d with","hIndexPrev : 6+Nat.succ d-1 = 6+d","hIndexNext : 6+Nat.succ d = (6+d)+1","rw [hIndexPrev, hIndexNext]","hChain (R-7)","hIndex : 6+(R-7) = R-1","rw [hIndex] at hAt","nine_tail_step v s R P (R-1)","change v 0 = v (R-1) at hSym","(by decide : (18 : Nat) ≠ 9)"])
  C("Finite whole-width obstruction "+s,nt.includes(s));
 C("Whole-width obstruction has no fixed width bound",nt.includes("(hR : 7 ≤ R)")&&!/:\s*R\s*(?:=|≤)\s*\d+/.test(nt));
 C("Tail induction preserves SAME V and S",U.count(nt,"canonical_exists")===0&&nt.includes("hVS (6+d)")&&nt.includes("hVS (R-1)"));
 const pair=U.decl(built.actualSource,"growing_nine_pair_impossible");
 for(const s of ["hVS : ∀ i, i < R → nextColumns v R i = s i","hVP : wordPrefix v 6 = [18,12,11,16,9,9]","hSP : wordPrefix s 6 = [9,12,5,9,6,9]","hSM5 : nextColumns s P 5 = 15","hVBack5 : backCarry v R 5 = 0","hSBack5 : backCarry s P 5 = 0","hVBack6 : backCarry v R 6 = 0","hSBack6 : backCarry s P 6 = 0"])
  C("Exact nine-tail base "+s,pair.includes(s));
 C("Both growth equations actually used at5",pair.includes("growing_equation v R 5 hv hVG")&&pair.includes("growing_equation s P 5 hs hSG"));
 C("Growing pair proof calls finite width induction once",U.count(pair,"growing_nine_tail_impossible v s R P")===1);
 C("No new enumeration in analytic helpers",!/\b(native_decide|interval_cases|fin_cases)\b/.test(input.actual.analytic_helpers));
 C("Closed numeral decisions only in analytic helpers",!input.actual.analytic_helpers.includes("all_goals")&&!input.actual.analytic_helpers.includes("cases hV"));
 const ext=U.decl(built.actualSource,"exterior_two_eighteen_clocks");
 C("Exact exterior clock helper",ext.includes("(q 0 = 2 → carry q L = 0) ∧ (q 0 = 18 → carry q L = 1)")&&ext.includes("back_column_equation q L 0"));
 const g=U.signature(built.genericSource,input.generic.endpoint),a=U.signature(built.actualSource,input.actual.endpoint);
 const p=U.signature(input.parent_source,"actual196_older_third_six_prefix_history");
 const original=input.accepted_api_sources["P196.Direct196Nongrowth.ActualElevenOlderIncomingForks"].text;
 const om=/^theorem ([A-Za-z0-9_']+)/m.exec(original),o=U.signature(original,om[1]);
 C("New generic8 unchanged numeric API shape",eq(g.names,["n","t","hn","ht","d","L","hd","hL"]));
 C("All original24 actual binders exact",a.binderText===o.binderText&&a.binderText===p.binderText&&a.names.length===24);
 C("Whole immediate parent conclusion exact",a.returnType.startsWith("("+p.returnType+") ∧\n"));
 const tmp=input.parent_audit.replace(/^example\b/m,"theorem parent_audit");
 const pas=U.signature(tmp.slice(0,tmp.lastIndexOf(":="))+" := by\n skip\n","parent_audit");
 const tmp2=built.actualAudit.replace(/^example\b/m,"theorem current_audit");
 const aas=U.signature(tmp2.slice(0,tmp2.lastIndexOf(":="))+" := by\n skip\n","current_audit");
 C("Whole expanded parent audit exact",aas.returnType.startsWith("("+pas.returnType+") ∧\n")&&aas.binderText===a.binderText);
 const marker="          ∃ (s : Nat → Nat) (P : Nat),\n";
 const ix=input.parent_extra.indexOf(marker)+marker.length;
 const old=input.parent_extra.slice(ix,-1).trim();
 C("Same retained S record literal",built.retained_S_record===old&&built.extra.includes("("+old+") ∧\n"));
 C("All earlier J/K/M records literal",built.extra.startsWith(input.parent_extra.slice(0,ix)));
 C("The new witness is only at t-10",U.count(input.actual.proof,"canonical_exists")===1&&input.actual.proof.includes("canonical_exists (orbit 196 (t-10))"));
 C("No reselected J/K/M/S",!input.actual.proof.includes("canonical_exists (orbit 196 (t-9))")&&input.actual.proof.includes("s, P, hSRecord, ?_⟩"));
 C("Exactly original three guards",built.extra.startsWith("    (r = 6 → columnSum d L 5 = 14 →\n      wordPrefix (columnSum c C) 5 = [4,14,2,16,8] →"));
 C("Both F5 alternatives survive literal parent",built.extra.includes("columnSum f U 5 = 6")&&built.extra.includes("columnSum f U 5 = 15"));
 C("M-back6 remains unassigned",!built.extra.includes("backCarry (columnSum m N) N 6")&&!a.binderText.includes("backCarry"));
 C("No stronger numeric hypothesis in public arguments",!a.binderText.includes("27 ≤ t")&&!a.binderText.includes("11 ≤ R")&&!a.binderText.includes("5 ≠ 9"));
 C("Current numeric width gives internal t27",input.actual.proof.includes("numeric196_width_bounds t")&&input.actual.proof.includes("hL17")&&input.actual.proof.includes("have ht27 : 27 ≤ t := by omega")&&2*17-7===27);
 C("Actual predecessor sufficiently late for rank9",27-10>9);
 C("Exact arithmetic step index rewrite",input.actual.proof.includes("show t-10+1 = t-9 by omega"));
 C("Canonical V transport joins retained S",input.actual.proof.includes("(step (orbit 196 (t-10))) w s (nextWidth (columnSum v R) R) P hw hsStep"));
 C("R>=11 and R<=P derived from actual width",input.actual.proof.includes("have hR11 : 11 ≤ R")&&input.actual.proof.includes("have hRP : R ≤ P")&&U.count(input.actual.proof,"unfold nextWidth at hWidth")===2);
 C("Actual whole six-column predecessor relation",input.actual.proof.includes("actual_mem_prefixPredecessors (columnSum v R) R 6")&&input.actual.proof.includes("simpa only [hPrefix6] using hAt"));
 C("New rank applies to SAME V",input.actual.proof.includes("196 (t-10) (by decide) (by omega) v R hv (by omega)"));
 C("Exact prefix take-to-five bridge",input.actual.proof.includes("(wordPrefix (columnSum v R) 6).take 5 =\n      wordPrefix (columnSum v R) 5 := rfl"));
 C("Retained source clock gives S growth",input.actual.proof.includes("hSG : carry (columnSum s P) P = 1")&&input.actual.proof.includes("exact hGrow.2.1"));
 C("Actual S emission supplies M5",input.actual.proof.includes("(hSM 5 (by omega)).trans hM15"));
 C("Finite tail invoked on SAME canonical coefficients",input.actual.proof.includes("growing_nine_pair_impossible (columnSum v R) (columnSum s P) R P"));
 C("Final clocks retain original S clock alternatives",input.actual.proof.includes("have hNP : N = P+1 := hGrow.2.2.1")&&input.actual.proof.includes("have hPN : P = N := hNoGrow.2.2"));
 C("Imported parent public table remains in lexical scope",built.actualSource.includes("open P196.Direct196Nongrowth.ActualElevenOlderThirdSixPrefixHistory"));
 C("Parent supplier called exactly once",U.count(input.actual.proof,"ActualElevenOlderThirdSixPrefixHistory.actual196_older_third_six_prefix_history")===1);
 const time=U.decl(input.accepted_api_sources["P196.Direct196Nongrowth.EarlierFiveAncestryCuts"].text,"numeric_time_le_rank");
 C("Accepted rank theorem reused directly",built.genericSource.includes("have hTime := EarlierFiveAncestryCuts.numeric_time_le_rank")&&!built.genericSource.includes("private theorem numeric_time_le_rank"));
 C("Accepted actual canonical rank API shape",time.includes("Canonical (orbit n t) d L → 5 ≤ L →")&&time.includes("t ≤ r := by"));
 C("Accepted exact short-width predicate instantiated",built.genericSource.includes("EarlierFiveAncestryCuts.shortWidthConflict w = true"));
 C("One private proof per row",([...built.genericSource.matchAll(/^private theorem checked_node_\d+ :/gm)]).length===189);
 for(const[k,v]of Object.entries({genericSource:built.genericSource,genericAudit:built.genericAudit,actualSource:built.actualSource,actualAudit:built.actualAudit})){
  C("Whole output pin "+k,eq(H.textPin(v),input.expected[k]),input.expected[k]);
  C("Balanced delimiters "+k,U.balanced(v));
  C("No proof admission or native execution tactic "+k,!/\b(sorry|admit|axiom|native_decide|unsafe|by_contra)\b/.test(v));
 }
 C("All new and inherited audit tables expanded",!/\b(sixPairs|fiveTriples|preliminaryTriples|forkSources|cutRoots)\b/.test(built.actualAudit));
 C("Generic four-root audit literal",built.genericAudit.includes(JSON.stringify(input.cut_roots))&&!built.genericAudit.includes("∉ cutRoots"));
 C("Unchanged declared resource options",["genericSource","actualSource"].every(k=>U.count(built[k],"set_option maxHeartbeats 4000000")===1&&U.count(built[k],"set_option maxRecDepth 100000")===1));
 for(const[k,md,s,aud]of [["generic",built.genericMetadata,g,built.genericAudit],["actual",built.actualMetadata,a,built.actualAudit]]){
  C("One public theorem and one audit example "+k,([...built[k+"Source"].matchAll(/^theorem /gm)]).length===1&&U.count(aud,"\nexample")===1);
  C("Full endpoint metadata "+k,md.full_endpoint_count===1&&md.endpoints[0].complete_public_header===s.header&&md.endpoints[0].source_type===s.source_type);
  C("All public arguments recorded "+k,eq(md.endpoints[0].argument_names,s.names)&&md.endpoints[0].argument_count===s.names.length);
  C("Expanded imported audit recorded "+k,md.endpoints[0].definition_expanded_imported_example===aud.slice(aud.indexOf("example"),aud.indexOf("\n#print")).trimEnd()+"\n");
  C("Uncompiled source status "+k,md.status==="SOURCE_ONLY_UNCOMPILED"&&md.scope.native===0);
 }
 C("Generic sole accepted import",eq(built.genericMetadata.literal_imports,["P196.Direct196Nongrowth.EarlierFiveAncestryCuts"]));
 C("Actual two intended imports",eq(built.actualMetadata.literal_imports,["P196.Direct196Nongrowth.ActualElevenOlderThirdSixPrefixHistory","P196.Direct196Nongrowth.OlderThirdEarlierPredecessorCuts"]));
 const pr=JSON.parse(parentReviewRaw);
 const ppin=H.textPin(parentReviewRaw),ap=input.authorities.parent_review;
 C("Genuine complete parent peer report pin",ppin.bytes===ap.bytes&&ppin.sha256===ap.sha256&&ppin.git_blob===ap.git_blob,ppin);
 C("Parent1766+25 source review is current",pr.passed===1766&&pr.failed===0&&pr.findings_count===25&&input.authorities.parent_review_status==="INDEPENDENT_SOURCE_REVIEW_1766_PLUS_25_PASS_NATIVE_PENDING");
 C("Parent source and audit still exact",eq(H.textPin(input.parent_source),input.authorities.parent_source)&&eq(H.textPin(input.parent_audit),input.authorities.parent_audit));
 C("Parent raw metadata preserved as history",eq(input.parent_metadata.source,H.textPin(input.parent_source))&&eq(input.parent_metadata.audit,H.textPin(input.parent_audit)));
 C("All execution counters explicitly zero",["host","native","provider_original","controller","refs"].every(k=>input.scope[k]===0));
 const texts=[
 "This pair preserves the whole actual24 six-prefix parent, all original24 caller arguments, and the SAME J/K/M/S witnesses.",
 "Only the original conclusion-side r=6, D5=14 and third H-prefix trigger the new result.",
 "The newly introduced V is canonical at t-10 and its actual transition joins the retained S at t-9.",
 "The four five-prefix cuts have a complete189-node inverse certificate with maximum rank9.",
 "Every certificate row uses the whole accepted inverse and is crosschecked by a separately coded iterative carry-state implementation.",
 "The existing accepted five-prefix numerical rank theorem supplies the actual orbit obstruction; its proof is reused rather than adapted.",
 "Every rank node satisfies the existing short-width predicate, including the reflected middle-parity condition.",
 "The current width L>=17 yields t>=27 internally, so the SAME V at t-10 occurs strictly later than rank9.",
 "All15 immediate V six-prefix predecessors are retained before the exact four five-prefix obstructions prune nine candidates.",
 "One preliminary V predecessor remains for each of the six prior correlated M/S pairs.",
 "The S5=9 preliminary pair forces actual lowV5=lowV6=1 and lowS5=lowS6=0.",
 "The two delayed growing emissions at5 force both back5 values to zero; reflection then forces both back6 values to zero.",
 "The new analytic step propagates V_i=S_i=9, lowV_(i+1)=1 and both reflected next carries zero through the SAME actual widths.",
 "Finite induction reaches V(R-1)=9, contradicting admissible symmetry and V0=18; this is not a finite-width census.",
 "This eliminates the complete S5=9 history, rather than asserting it has no short continuation.",
 "The surviving M1=2 case has S5=18, two genuine growing transitions, P=R+1 and N=R+2.",
 "All four M1=11 histories remain, with both transitions nongrowing and N=P=R.",
 "Both inherited F5 alternatives remain; no M-back6 value is introduced or constrained by the new conclusion.",
 "The final five correlated triples are necessary actual-history consequences, not full-word realizability certificates.",
 "The whole expanded audit preserves the prior expanded parent and replaces the new five-triple table by its literal rows.",
 "The current parent has genuine1766+25 independent source review; its native status remains separate and pending in this packet.",
 "The nine-tail and exterior-clock helpers are new authored proofs from exact accepted Foundation equations, not mislabeled copied private bodies.",
 "All checks here are cloud DATA/source checks; no host, Lean, native, provider-original, controller, ref, or admission action occurred."
 ];
 texts.forEach((text,i)=>findings.push({id:i+1,text}));
 return {schema:"p196-third-nine-tail-author-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks_passed:checks.length,findings_count:findings.length,checks,findings,
 sources:{generic:H.textPin(built.genericSource),actual:H.textPin(built.actualSource)},audits:{generic:H.textPin(built.genericAudit),actual:H.textPin(built.actualAudit)},
 public_arguments:[8,24],full_endpoint_count:2,parent_packet:input.authorities.parent_packet,parent_review:input.authorities.parent_review,
 certificate:{nodes:189,edges,roots:4,maximum_rank:9,immediate_predecessors:immediate,preliminary_triples:6,final_triples:input.final_triples},
 declared_limits:{maxHeartbeats:4000000,maxRecDepth:100000},execution:{cloud_data:true,host:0,native:0,provider_original:0,refs:0},scope:input.scope};
};
