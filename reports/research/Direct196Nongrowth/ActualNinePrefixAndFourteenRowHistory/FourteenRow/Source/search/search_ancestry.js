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




function searchAncestry(I) {
  const checks=[];
  const ck=(name,value,evidence=null)=>{checks.push({name,passed:!!value,evidence});if(!value)throw new Error(name);};
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const S=JSON.parse(I.saved_center_input_raw), G=JSON.parse(S.graphRaw);
  ck("Exact saved center input",H.textPin(I.saved_center_input_raw).git_blob===I.pins.saved_center_input.git_blob);
  ck("Exact fixed partial graph",H.textPin(S.graphRaw).git_blob===I.pins.saved_graph.git_blob);
  ck("Exact previous six-attempt report",H.textPin(I.previous_modular_report_raw).git_blob===I.pins.previous_modular_report.git_blob);
  const prior=JSON.parse(I.previous_modular_report_raw);
  ck("Previous attempts are recorded exactly",eq(I.previously_tested,prior.attempts.map(a=>({edge:a.edge,prefix_index:a.prefix_index,status:a.status}))));
  ck("Partial graph dimensions are fixed",G.states.length===2048&&G.edges.length===3706);
  const priorKeys=new Set(I.previously_tested.map(a=>a.edge+"/"+a.prefix_index));
  const allowed=new Set(I.allowed_late_mod99);
  const mod=(n,m)=>((n%m)+m)%m;
  const pow10=(i)=>i%2===0?1:10;
  const rowValue=(q)=>{let n=0n;for(let i=q.length-1;i>=0;i--)n=n*10n+BigInt(q[i]);return n;};
  const reverse=(n)=>BigInt(n.toString().split("").reverse().join(""));
  const digits=(n)=>n.toString().split("").reverse().map(Number);
  const columns=(ds)=>ds.map((d,i)=>d+ds[ds.length-1-i]);
  const admissible=(q)=>q.length>0&&q[0]>0&&q.every((v,i)=>Number.isInteger(v)&&v>=0&&v<=18&&v===q[q.length-1-i]&&(i!==q.length-1-i||v%2===0));
  function foldedStep(q) {
    const carry=[0], output=[];
    for(const c of q){output.push((c+carry.at(-1))%10);carry.push(Math.floor((c+carry.at(-1))/10));}
    const grow=carry.at(-1), emitted=output.concat(grow?[grow]:[]);
    return {q:q.slice(),carry,output,grow,next:columns(emitted)};
  }
  function savedPath(u) {
    const seen=new Set(), back=[u];
    while(G.parents[u]){
      if(seen.has(u))throw new Error("Saved parent cycle");
      seen.add(u);
      const p=G.parents[u];
      ck("Saved parent edge identity "+u,eq(G.edges[p.edge],[p.from,u]));
      u=p.from;back.push(u);
    }
    return back.reverse();
  }
  function pairOptions(a,b,d,c,x,grow,outer) {
    if(outer&&c===0)return [];
    const out=[];
    for(let bp=0;bp<=1;bp++){
      if(Math.floor((c+bp)/10)!==b)continue;
      const ap=Math.floor((c+a)/10),lo=(c+a)%10,hi=(c+bp)%10;
      if(ap>1||(grow?lo+d:lo+hi)!==x)continue;
      out.push({a:ap,b:bp,d:grow?hi:-1,c});
    }
    return out;
  }
  function inverse(qX,grow) {
    const L=qX.length-grow,half=Math.floor(L/2),layers=[];
    const initial={a:0,b:grow,d:grow?1:-1,r:0,prev:-1,c:-1,dl:-1,dh:-1};
    let current=[initial];layers.push(current);
    const summaries=[{column:0,count:1}];
    for(let i=0;i<half;i++){
      const next=[],byKey=new Map(),wi=pow10(i),wj=pow10(L-1-i);
      for(let pi=0;pi<current.length;pi++){
        const st=current[pi];
        for(let c=0;c<=18;c++)for(const tr of pairOptions(st.a,st.b,st.d,c,qX[i],grow,i===0)){
          let loMin=Math.max(0,c-9),loMax=Math.min(9,c);
          if(i===0)loMax=Math.min(loMax,c-1);
          for(let dl=loMin;dl<=loMax;dl++){
            const dh=c-dl,r=mod(st.r+dl*wi+dh*wj,99);
            const key=[tr.a,tr.b,tr.d,r].join(",");
            if(!byKey.has(key)){byKey.set(key,next.length);next.push({...tr,r,prev:pi,dl,dh});}
          }
        }
      }
      current=next;layers.push(current);
      summaries.push({column:i+1,count:current.length});
      if(current.length===0)break;
    }
    const closures=[];
    if(layers.length===half+1&&current.length){
      for(let si=0;si<current.length;si++){
        const st=current[si];
        if(L%2===1){
          for(let c=0;c<=18;c+=2){
            const ap=Math.floor((c+st.a)/10),z=(c+st.a)%10;
            if(ap!==st.b||2*z!==qX[half])continue;
            const r=mod(st.r+(c/2)*pow10(half),99);
            if(allowed.has(r))closures.push({state:si,center:c,residue:r});
          }
        }else if(st.a===st.b&&2*st.d===qX[half]&&allowed.has(st.r)){
          closures.push({state:si,center:null,residue:st.r});
        }
      }
    }
    let realization=null;
    if(closures.length){
      const close=closures[0],q=Array(L).fill(0),ds=Array(L).fill(0);
      let si=close.state;
      for(let depth=half;depth>0;depth--){
        const st=layers[depth][si],i=depth-1;
        q[i]=q[L-1-i]=st.c;ds[i]=st.dl;ds[L-1-i]=st.dh;si=st.prev;
      }
      if(L%2){q[half]=close.center;ds[half]=close.center/2;}
      const n=rowValue(ds),z=foldedStep(q);
      ck("Recovered predecessor admissible",admissible(q));
      ck("Recovered predecessor canonical realization",n>0n&&ds.at(-1)>0&&eq(digits(n),ds)&&eq(columns(ds),q));
      ck("Recovered predecessor exact growth and whole X word",z.grow===grow&&eq(z.next,qX));
      ck("Recovered predecessor ordinary reverse-add",rowValue(q)===n+reverse(n)&&eq(columns(digits(n+reverse(n))),qX));
      ck("Recovered predecessor exact residue",Number(n%99n)===close.residue&&allowed.has(close.residue));
      realization={width:L,grow,q,digits:ds,integer:n.toString(),residue:close.residue};
    }
    return {width:L,grow,frontier_counts:summaries,first_empty_column:current.length===0?layers.length-2:null,
      reachable_layers:layers.map(layer=>layer.map(st=>[st.a,st.b,st.d,st.r])),
      accepting_closures:closures,realization};
  }
  function validateHistory(realization,qX,ids,trace,edge,prefixIndex) {
    let n=BigInt(realization.integer);const rows=[],steps=[];
    const startPhase=I.allowed_late_mod99.indexOf(Number(n%99n));
    for(let r=0;r<14;r++){
      const ds=digits(n),q=columns(ds),z=foldedStep(q);
      ck("New fourteen-row admissibility "+edge+"/"+prefixIndex+"/"+r,admissible(q));
      ck("New fourteen-row word value "+edge+"/"+prefixIndex+"/"+r,rowValue(q)===n+reverse(n));
      ck("New fourteen-row modular phase "+edge+"/"+prefixIndex+"/"+r,
         Number(n%99n)===I.allowed_late_mod99[(startPhase+r)%6]&&n%11n===0n&&n%3n!==0n);
      rows.push({name:I.row_names[r],integer:n.toString(),width:ds.length,digits:ds,q,carry:z.carry,output:z.output,grow:z.grow,
        residues:{mod3:Number(n%3n),mod9:Number(n%9n),mod11:Number(n%11n),mod99:Number(n%99n)},
        necessary_late_time_mod6:(startPhase+r)%6,folded_value_residue:Number(rowValue(q)%99n)});
      if(r<13){const next=n+reverse(n);steps.push({from:I.row_names[r],to:I.row_names[r+1],n:n.toString(),reversed:reverse(n).toString(),next:next.toString()});n=next;}
    }
    ck("New actual X word equals saved candidate",eq(rows[1].q,qX));
    const expected=[realization.grow,...I.expected_X_to_D_clocks];
    const clock=rows.slice(0,13).map(r=>r.grow);
    const clocksOK=eq(clock,expected);
    const prefixOK=Object.entries(S.fixed_prefixes).every(([name,p])=>eq(rows[I.row_names.indexOf(name)].q.slice(0,p.length),p));
    const get=(name)=>rows[I.row_names.indexOf(name)];
    const N=get("M").width,cut=get("K").q.findIndex((v,i)=>i>=7&&v!==9);
    const tuple=["K","J","C","B","F"].map(name=>get(name).q[cut]);
    const guard=get("M").q[6]===trace.M6&&[3,12].includes(get("M").q[6])&&get("F").q[5]===6&&get("K").q[5]===12;
    const centerOK=cut>=7&&2*cut===N&&eq(tuple,[6,14,8,18,16])&&get("M").q[cut-1]===get("M").q[cut]&&[3,12].includes(get("M").q[cut]);
    return {valid:clocksOK&&prefixOK&&guard&&centerOK,clocksOK,prefixOK,guard,centerOK,
      ending_edge:edge,prefix_index:prefixIndex,seed_trace:trace,path_state_ids:ids,N,current_width:get("D").width,
      first_K_non_nine:cut,center_tuple:tuple,clock,necessary_Y_time_mod6:startPhase,rows,steps,
      scope:"Fourteen explicit canonical rows and thirteen numeric reverse-add steps; necessary late196 residues, no actual196 reachability."};
  }
  const attempts=[],witnesses=[],centers=[],seenWords=new Map();
  let stopped=false,newTargets=0,inverseRuns=0;
  for(let ei=0;ei<G.edges.length&&!stopped;ei++){
    const [u,v]=G.edges[ei],a=G.states[u],b=G.states[v];
    if(b[0]%2!==0||b[2]!==a[1]||![1,2,3,4].every(r=>b[3*r+1]===b[3*r+2])||![3,12].includes(b[12]))continue;
    centers.push(ei);
    const ids=savedPath(u).concat(v),trace=G.seedTraces.find(t=>t.state===ids[0]),seedRow=S.seedRows[trace?.old_row];
    ck("Saved seed row available "+ei,!!trace&&!!seedRow);
    for(let pi=0;pi<S.prefixes.length;pi++){
      const key=ei+"/"+pi;
      if(priorKeys.has(key)){attempts.push({edge:ei,prefix_index:pi,status:"SKIPPED_PREVIOUSLY_TESTED"});continue;}
      const left=S.prefixes[pi].concat(seedRow.six.X6,ids.map(id=>G.states[id][0]));
      const qX=left.concat(left.slice(0,-1).reverse()),wordKey=qX.join(",");
      if(eq(qX,I.failed_X_word)){attempts.push({edge:ei,prefix_index:pi,status:"SKIPPED_EXACT_FAILED_WORD"});continue;}
      if(seenWords.has(wordKey)){attempts.push({edge:ei,prefix_index:pi,status:"SKIPPED_DUPLICATE_WORD",prior:seenWords.get(wordKey)});continue;}
      seenWords.set(wordKey,key);newTargets++;
      ck("Saved path candidate symmetry and even center "+key,admissible(qX));
      const foldedResidue=Number(rowValue(qX)%99n);
      const item={edge:ei,prefix_index:pi,path_state_ids:ids,seed:ids[0],old_row:trace.old_row,X_width:qX.length,qX,folded_value_mod99:foldedResidue};
      if(!allowed.has(foldedResidue)){item.status="REJECTED_NECESSARY_FOLDED_MOD99";attempts.push(item);continue;}
      item.inverses=[];
      for(const grow of [0,1]){
        const inv=inverse(qX,grow);inverseRuns++;item.inverses.push(inv);
        if(inv.realization){
          const history=validateHistory(inv.realization,qX,ids,trace,ei,pi);
          item.history_summary={valid:history.valid,clocksOK:history.clocksOK,prefixOK:history.prefixOK,guard:history.guard,centerOK:history.centerOK};
          if(history.valid){witnesses.push(history);item.status="EXACT_FOURTEEN_ROW_MOD99_WITNESS";break;}
        }
      }
      if(!item.status)item.status=item.inverses.some(v=>v.realization)?"PREDECESSOR_EXISTS_FUTURE_GUARD_FAILED":"NO_MODULAR_PREDECESSOR_FOR_THIS_SAVED_WORD";
      attempts.push(item);
      if(witnesses.length>=I.max_witnesses){stopped=true;break;}
    }
  }
  ck("No previous six candidate was reinverted",attempts.filter(a=>priorKeys.has(a.edge+"/"+a.prefix_index)).every(a=>a.status==="SKIPPED_PREVIOUSLY_TESTED"));
  return {schema:"p196-saved-center-fourteen-row-ancestry-report-v1",status:witnesses.length?"EXPLICIT_FOURTEEN_ROW_MOD99_HISTORY":"NO_WITNESS_IN_CHECKED_SAVED_PARENT_PATHS",
    input_pins:I.pins,saved_graph:{...I.pins.saved_graph,states:G.states.length,edges:G.edges.length,partial:true},
    checks,passed:checks.length,visited_center_edges:centers,previous_six:I.previously_tested,new_targets:newTargets,inverse_runs:inverseRuns,
    stopped_after_witness:stopped,attempts,witnesses,
    operations:I.operations,
    qualifications:["Only the fixed saved parent-tree paths and present center endings are covered; other paths of this partial graph and the full graph are not exhausted.",
      "The inverse states preserve both carry directions, the full output word, actual canonical digit splits and the exact predecessor residue modulo99.",
      "A positive report is a finite numeric history with necessary modular phases, not an occurrence in the196 orbit.",
      "No graph/rank producer, previous finite history, author source builder, Lean/native or host process was executed."]};
}
