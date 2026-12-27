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




function investigate(I){
 const checks=[],attempts=[],witnesses=[],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function ck(name,pass,evidence){checks.push({name,passed:!!pass,...(evidence===undefined?{}:{evidence})});if(!pass)throw Error(name);}
 function exact(raw,p,name){const x=H.textPin(raw);for(const k of["bytes","sha256","git_blob"])ck(name+" "+k,x[k]===p[k]);}
 exact(I.saved_input_raw,I.pins.input,"saved input");exact(I.original_center_code_raw,I.pins.code,"original code");exact(I.original_center_report_raw,I.pins.report,"original report");
 const base=JSON.parse(I.saved_input_raw),g=JSON.parse(base.graphRaw),old=JSON.parse(I.original_center_report_raw);
 exact(base.graphRaw,base.graphPin,"saved partial graph");
 ck("partial graph status retained",g.complete===false);
 const names=["X","W","V","S","M","K","J","C","B","F","A","E","D"];
 function value(ds){let n=0n,p=1n;for(const d of ds){n+=BigInt(d)*p;p*=10n;}return n;}
 function mod11(n){return Number((BigInt(n)%11n+11n)%11n);}
 function reverse(n){let r=0n;for(let x=n;x>0n;x/=10n)r=10n*r+x%10n;return r;}
 function digits(n){return n.toString().split("").reverse().map(Number);}
 function columns(n){const ds=digits(n);return ds.map((d,i)=>d+ds[ds.length-1-i]);}
 function step(q){const c=[0],ds=[];for(const a of q){ds.push((a+c[c.length-1])%10);c.push(Math.floor((a+c[c.length-1])/10));}const grow=c[c.length-1];if(grow)ds.push(grow);return {q:q.slice(),carry:c,digits:ds,grow,next:ds.map((d,i)=>d+ds[ds.length-1-i])};}
 function adm(q){return q.length>0&&q[0]>0&&q.every((v,i)=>v>=0&&v<=18&&v===q[q.length-1-i]&&(i!==q.length-1-i||v%2===0));}
 function pathTo(u){const seen=new Set(),path=[u];while(g.parents[u]){if(seen.has(u))throw Error("Parent cycle");seen.add(u);const p=g.parents[u];if(!same(g.edges[p.edge],[p.from,u]))throw Error("Parent edge mismatch");u=p.from;path.push(u);}return path.reverse();}
 function centerEdge(edge){const[a,b]=edge,x=g.states[a],y=g.states[b];return y[0]%2===0&&y[2]===x[1]&&[1,2,3,4].every(r=>y[3*r+1]===y[3*r+2])&&[3,12].includes(y[12]);}
 const centerEdges=[];for(let ei=0;ei<g.edges.length;ei++)if(centerEdge(g.edges[ei]))centerEdges.push(ei);
 ck("original center edge retained",centerEdges.includes(old.witnesses[0].edge));
 outer:for(const edge of centerEdges){
  const[u,v]=g.edges[edge],ids=pathTo(u).concat(v),trace=g.seedTraces.find(t=>t.state===ids[0]);
  if(!trace)throw Error("Missing seed trace");const six=base.seedRows[trace.old_row];if(!six)throw Error("Missing six-row record");
  for(let pi=0;pi<base.prefixes.length;pi++){
   const left=base.prefixes[pi].concat(six.six.X6,ids.map(id=>g.states[id][0])),center=left.length-1,qX=left.concat(left.slice(0,-1).reverse());
   const residue=mod11(value(qX)),alt=qX.reduce((s,a,i)=>s+(i%2?-a:a),0);
   ck("whole alternating residue "+attempts.length,residue===mod11(alt));
   const a={edge,prefix_index:pi,seed:ids[0],old_row:trace.old_row,path_length:ids.length,X_width:qX.length,center_X:center,residue};
   attempts.push(a);
   if(residue!==0){a.status="REJECTED_MOD11";continue;}
   const history=[];let q=qX;for(let r=0;r<13;r++){const z=step(q);history.push(z);q=z.next;}
   const clockOK=history.slice(0,12).every((z,r)=>z.grow===I.expected_clock[r]);
   const prefixOK=Object.entries(base.fixed_prefixes).every(([name,p])=>same(history[names.indexOf(name)].q.slice(0,p.length),p));
   const guard=history[4].q[6]===trace.M6&&[3,12].includes(history[4].q[6])&&history[9].q[5]===6&&history[5].q[5]===12;
   const allAdm=history.every(z=>adm(z.q));
   const stateOK=ids.every((id,j)=>{const i=j+7,s=g.states[id];return [0,1,2,3,4].every(r=>history[r].q[i]===s[3*r]&&history[r].carry[i+1]===s[3*r+1]&&history[r].carry[history[r].q.length-i-1]===s[3*r+2]);});
   const N=history[4].q.length,cut=history[5].q.findIndex((v,i)=>i>=7&&v!==9),tuple=[5,6,7,8,9].map(r=>history[r].q[cut]);
   const exitOK=cut>=7&&cut+cut===N&&cut<N-5&&same(tuple,[6,14,8,18,16]);
   Object.assign(a,{clockOK,prefixOK,guard,allAdm,stateOK,exitOK,current_prefix:history[12].q.slice(0,12),cut,N});
   if(!(clockOK&&prefixOK&&guard&&allAdm&&stateOK&&exitOK)){a.status="REJECTED_COMPLETE_CLOSURE";continue;}
   const ds=Array(qX.length).fill(0);
   for(let i=0;i<qX.length;i++){const j=qX.length-1-i;if(i>j)break;if(i===j)ds[i]=qX[i]/2;else{ds[i]=Math.min(qX[i],9);ds[j]=qX[i]-ds[i];}}
   let n=value(ds);ck("positive canonical realization",n>0n&&ds[ds.length-1]>0&&same(columns(n),qX));
   const integers=[],rows=[],steps=[];
   for(let r=0;r<13;r++){
    const z=history[r],d=digits(n);
    ck("exact canonical row "+r,same(columns(n),z.q)&&d.length===z.q.length);
    ck("integer row divisible by11 "+r,mod11(n)===0);
    integers.push(n.toString());
    rows.push({name:names[r],integer:n.toString(),width:d.length,digits_little_endian:d,q:z.q,carry:z.carry,back:Array.from({length:z.q.length+1},(_,i)=>z.carry[z.q.length-i]),grow:z.grow,integer_mod11:mod11(n),folded_value_mod11:mod11(value(z.q))});
    if(r<12){const rev=reverse(n),next=n+rev;ck("independent reversal agreement "+r,rev===BigInt(n.toString().split("").reverse().join("")));ck("exact folded integer step "+r,next===value(z.q));steps.push({row:names[r],from:n.toString(),reverse:rev.toString(),to:next.toString()});n=next;}
   }
   a.status="EXACT_MOD11_COMPATIBLE_FINITE_WITNESS";
   witnesses.push({ending_edge:edge,prefix_index:pi,seed_trace:trace,path_state_ids:ids,center_X:center,N,current_width:rows[12].width,first_K_non_nine:cut,clock:rows.slice(0,12).map(z=>z.grow).join(""),initial_digits_little_endian:ds,integers,rows,steps,initial_mod11:0,initial_folded_value_mod11:0,center_tuple:tuple});
   break outer;
  }
 }
 return {schema:"p196-mod11-compatible-finite-center-analysis-v1",status:witnesses.length?"EXACT_MOD11_COMPATIBLE_FINITE_HISTORY":"NO_WITNESS_IN_INSPECTED_SAVED_PARENT_PATHS",input:H.textPin(U.json(I)),saved_graph:base.graphPin,checks,passed:checks.length,center_edges:centerEdges,attempts,witnesses,cycle_route_executed:false,
 scope:{new_graph_states:0,new_graph_edges:0,graph_census_reexecuted:false,original_center_builder_executed:false,whole_X_predecessor_DP_executed:false,native:0,host:0,provider_original:0,ref:0,new_lease:0},
 qualification:["Only existing saved parent paths to existing center-compatible edges were inspected.","The saved graph is partial; no negative conclusion about all paths or widths is justified.","Zero mod11 meets one necessary late actual196 condition only. No actual196 ancestry follows.","Any finite witness is DATA/source-only until separate Lean verification."]};
}
