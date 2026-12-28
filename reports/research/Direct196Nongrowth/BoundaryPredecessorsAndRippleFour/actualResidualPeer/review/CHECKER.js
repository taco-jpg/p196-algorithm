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
      if(!stack.length && s.slice(i,i+2)===":=") { end=i; break; }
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







function reviewActualResidual(I){
  const checks=[],check=(id,pass,evidence)=>{const item={id,pass:!!pass,evidence};checks.push(item);if(!pass){const e=new Error("Actual residual peer failure: "+id);e.partial={checks,failed:item};throw e;}};
  const norm=s=>s.replace(/\s+/g," ").trim(),B=I.bodies,P=I.pins;
  for(const[k,raw]of Object.entries(B))check("pin."+k,JSON.stringify(H.textPin(raw))===JSON.stringify(P[k]),P[k]);
  const fixed={source:"93fbd3ae8c334f31dc8efaafa722f412d7e7fb0c",audit:"03426a79ad69b76bf59e1a84e3cb18a0361e667c",parent:"2bf60b0029d9b23b5061946262c47f325f20a5e2",parent_audit:"a7a7b2e1255c12f047622a7bcecbc8c1dc4eedcc",core:"98ddadaabd7b864d2daebe93a5dfa5a6dda29963",core_audit:"37291a5769758bfb31bd3cdd881dff9e93bb1790",foundation:"8a865176625283648a8a20dd2411ed77670eb0a2"};
  for(const[k,v]of Object.entries(fixed))check("selected."+k,P[k].git_blob===v,v);
  const sig=U.signature(B.source,I.names.name),parent=U.signature(B.parent,I.names.parentName);
  check("public.arity",sig.names.length===8,sig.names);
  check("public.names",JSON.stringify(sig.names)===JSON.stringify(I.expected.args),sig.names);
  check("public.domain",norm(sig.binderText)===norm(I.expected.domain),sig.binderText);
  check("public.full_type",norm(sig.source_type)===norm(I.expected.fullType),sig.source_type);
  check("public.same_parent_domain",norm(parent.binderText)===norm(sig.binderText),parent.binderText);
  const edit=JSON.parse(B.edits);
  check("inverse.end_unique",U.count(B.parent,edit.oldEnd)===1,edit.oldEnd);
  check("inverse.source_forward",edit.headerInsert+B.parent.replace(edit.oldEnd,edit.newEnd)===B.source,"Whole parent plus exact additive theorem.");
  check("inverse.source_backward",B.source.slice(edit.headerInsert.length).replace(edit.newEnd,edit.oldEnd)===B.parent,"Exact inverse.");
  check("inverse.audit",B.parent_audit+edit.auditSuffix===B.audit,"Whole old audit retained.");
  check("inverse.only_new_import",edit.headerInsert==="import P196.Direct196Nongrowth.UniformEvenResidual\n",edit.headerInsert);
  const proof=B.source.slice(sig.end,B.source.indexOf("\n#print axioms "+I.names.name,sig.end));
  const clean=proof.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  check("public.no_placeholder",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(clean),"New proof has no placeholder/native tactic.");
  check("public.source_axiom_query",B.source.includes("#print axioms "+I.names.name),I.names.name);
  const ex=edit.auditSuffix.replace(/^([\s\S]*?)\bexample\b/,"theorem __audit");
  const audit=U.signature(ex,"__audit");
  check("audit.full_type",norm(audit.source_type)===norm(sig.source_type),H.textPin(audit.source_type));
  check("audit.arity",audit.names.length===8,audit.names);
  for(let i=0;i<8;i++)check("audit.operand."+i,audit.names[i]===I.expected.args[i],audit.names[i]);
  const application=ex.slice(audit.end).match(/^:=\s*by\s*([\s\S]*?)(?=\n#print axioms)/);
  check("audit.applied",!!application&&norm(application[1])==="exact "+I.names.fqn+" "+I.expected.args.join(" "),application?norm(application[1]):null);
  check("audit.axiom_query",edit.auditSuffix.includes("#print axioms "+I.names.fqn),I.names.fqn);

  const close={")":"(","]":"[","}":"{","⟩":"⟨"};
  function outer(s){s=s.trim();while(s[0]==="("){let depth=0,end=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")depth++;else if(s[i]===")"&&--depth===0){end=i;break;}}if(end!==s.length-1)break;s=s.slice(1,-1).trim();}return s;}
  function split(s,token){s=outer(s);const stack=[];for(let i=0;i<s.length;i++){const c=s[i];if(!stack.length&&s.slice(i,i+token.length)===token)return[s.slice(0,i).trim(),s.slice(i+token.length).trim()];if("([{⟨".includes(c))stack.push(c);else if(")]}⟩".includes(c)){if(stack.pop()!==close[c])throw Error("Unbalanced logical source");}}throw Error("No top-level "+token);}
  const equal=(a,b)=>norm(outer(a))===norm(outer(b));
  function exists(s){s=outer(s);if(!s.startsWith("∃ "))throw Error("Existential required");return split(s,",");}
  function frame(rt){const[x,e]=split(rt,"∧"),[bind,payload]=exists(e),[hist,rest]=split(payload,"∧");const guards=[];let branch=rest;for(let n=0;n<6;n++){const p=split(branch,"→");guards.push(p[0]);branch=p[1];}return{x,bind,hist,guards,branch:outer(branch)};}
  const old=frame(parent.returnType),cur=frame(sig.returnType);
  for(const key of["x","bind","hist"])check("retention."+key,equal(old[key],cur[key]),cur[key]);
  check("retention.guards",old.guards.every((g,i)=>equal(g,cur.guards[i])),cur.guards);
  const [kept,added]=split(cur.branch,"∧");
  check("retention.whole_old_branch",equal(kept,old.branch),{old:H.textPin(outer(old.branch)),kept:H.textPin(outer(kept))});
  const oldLast=split(old.branch,"∧")[1],[oldNine,oldEx]=split(oldLast,"→"),[newNine,newEx]=split(added,"→");
  check("retention.nine_antecedent",equal(oldNine,newNine),newNine);
  const[oldBind,oldBody]=exists(oldEx),[newBind,newBody]=exists(newEx);
  check("retention.same_a_N_j",equal(oldBind,newBind),newBind);
  const[before,addition]=split(newBody,"∧");
  check("retention.whole_witness_payload",equal(before,oldBody),{old:H.textPin(outer(oldBody)),kept:H.textPin(outer(before))});
  check("retention.exact_addition",equal(addition,I.expected.added),addition);

  const core12=U.signature(B.core,"first_small_return_before_midpoint"),core10=U.signature(B.core,"cropped_growing_return");
  check("supplier.core12_type",norm(core12.source_type)===norm(I.expected.core12),core12.source_type);
  check("supplier.core10_type",norm(core10.source_type)===norm(I.expected.core10),core10.source_type);
  const canonical=U.signature(B.foundation,"canonical_admissible");
  check("supplier.canonical_full4",norm(canonical.source_type)==="(n : Nat) (d : Nat → Nat) (L : Nat) (hc : Canonical n d L) : Admissible L (columnSum d L)",canonical.source_type);
  const cp=JSON.parse(B.core_peer),ip=JSON.parse(B.incoming_peer_binding),late=JSON.parse(B.late_parent_binding),pp=JSON.parse(B.parity_peer),intp=JSON.parse(B.interruption_peer);
  check("receipt.core169",cp.source.git_blob===P.core.git_blob&&cp.audit.git_blob===P.core_audit.git_blob&&cp.counts.checks===169,cp.binding);
  check("receipt.incoming153",ip.selected.some(x=>x.source.git_blob===P.parent.git_blob&&x.audit.git_blob===P.parent_audit.git_blob)&&ip.counts.checks===153,ip.report);
  check("receipt.late_parent_exact",late.selectedParent.source.git_blob===P.parent.git_blob&&late.laterIndependent.complete.git_blob===P.incoming_peer.git_blob,late.laterIndependent);
  check("receipt.parity625",ip.reused.parent625.complete===P.parity_peer.git_blob&&pp.counts.checks===625,ip.reused.parent625);
  check("receipt.interruption272",ip.reused.parent272.complete===P.interruption_peer.git_blob,ip.reused.parent272);
  check("receipt.no_old_replay",Object.values(I.reuse).filter(x=>x&&typeof x==="object").every(x=>x.replayed===false),"169/153/625/272/383 receipts reused only.");
  check("history.pending_label_retained",JSON.parse(B.metadata).qualification.reuse.includes("independent-pending"),"Original author label unchanged; later peer separately bound.");

  function args(s,start,count){const out=[];let p=start;for(let n=0;n<count;n++){while(p<s.length&&/\s/.test(s[p]))p++;const begin=p;if("([{⟨".includes(s[p]||"\0")){const stack=[s[p++]];while(stack.length&&p<s.length){const c=s[p++];if("([{⟨".includes(c))stack.push(c);else if(")]}⟩".includes(c)&&stack.pop()!==close[c])throw Error("Argument delimiter");}if(stack.length)throw Error("Argument unclosed");}else{const m=/^[A-Za-z_][A-Za-z_0-9'.]*|^[0-9]+/.exec(s.slice(p));if(!m)return null;p+=m[0].length;}out.push({text:s.slice(begin,p),start:begin,end:p});}return{args:out,end:p};}
  const quote=s=>s.replace(/[.*+?^$(){}|[\]\\]/g,"\\$&");
  const candidates=[];
  for(const sp of I.calls){const re=new RegExp("(?<![A-Za-z_0-9'.])"+quote(sp.name)+"(?![A-Za-z_0-9'.])","g");for(const m of proof.matchAll(re)){if(/\b(?:have|let|at)\s*$/.test(proof.slice(Math.max(0,m.index-20),m.index)))continue;const a=args(proof,m.index+m[0].length,sp.arity);if(a)candidates.push({name:sp.name,start:m.index,nameEnd:m.index+m[0].length,...a});}}
  const actual=candidates.filter(c=>!candidates.some(d=>d!==c&&d.start<c.start&&d.args.some(a=>a.start===c.start&&a.end===c.nameEnd)));
  let callCount=0,operandCount=0;const calls=[];
  for(const sp of I.calls){const got=actual.filter(x=>x.name===sp.name).sort((a,b)=>a.start-b.start);check("call."+sp.name+".count",got.length===sp.applications.length,{expected:sp.applications.length,actual:got.length});for(let n=0;n<sp.applications.length;n++){const e=args(sp.applications[n],0,sp.arity);check("call."+sp.name+"."+n+".complete",!!e&&e.end===sp.applications[n].length,sp.applications[n]);for(let k=0;k<sp.arity;k++)check("operand."+sp.name+"."+n+"."+k,norm(got[n].args[k].text)===norm(e.args[k].text),{actual:got[n].args[k].text,expected:e.args[k].text});calls.push({name:sp.name,args:got[n].args.map(a=>a.text)});callCount++;operandCount+=sp.arity;}}
  check("call.totals",callCount===19&&operandCount===93,{callCount,operandCount});
  const finishAt=proof.indexOf("have hFinish"),finish=U.signature(proof.slice(finishAt).replace(/^have /,"theorem "),"hFinish");
  check("local.finish13",JSON.stringify(finish.names)===JSON.stringify(I.expected.finishNames),finish.source_type);
  check("local.finish_same_row",norm(finish.returnType)==="P196.Direct196Nongrowth.UniformEvenResidual.EvenResidual q u N j r",finish.returnType);
  const beforeAt=proof.indexOf("have hBeforeAt"),beforeSig=U.signature(proof.slice(beforeAt).replace(/^have /,"theorem "),"hBeforeAt");
  check("local.before3",beforeSig.names.join(" ")==="r hRange hDelayed",beforeSig.source_type);

  function defbody(name){const s=I.definitions[name].raw;return s.slice(s.indexOf(":=")+2).replace(/\/--[\s\S]*$/,"").trim();}
  function conjs(s){const a=[];let rest=outer(s);for(;;){const outerBinder=/^(?:∀|∃)\s/.test(rest);const lowerPrecedence=["→","↔","∨"].some(t=>{try{split(rest,t);return true;}catch(e){if(!String(e).startsWith("Error: No top-level"))throw e;return false;}});if(outerBinder||lowerPrecedence){a.push(rest);return a;}try{const p=split(rest,"∧");a.push(outer(p[0]));rest=outer(p[1]);}catch(e){if(!String(e).startsWith("Error: No top-level"))throw e;a.push(rest);return a;}}}
  for(const[name,d]of Object.entries(I.definitions))check("definition."+name,B[d.key].includes(d.raw),H.textPin(d.raw));
  const incoming=conjs(defbody("NineIncoming"));check("projection.outer_ten",equal(conjs(incoming[0])[0],"p 0 = 10"),conjs(incoming[0])[0]);
  const prefix=conjs(defbody("ThreeZeroPrefix"));check("projection.current_one_seven",equal(prefix[1],"u 1 = 7"),prefix[1]);
  const history=conjs(defbody("EarlierHistory").replace(/^let u := columnSum p L\s*/,""));
  check("projection.history8",history.length===8,history.length);
  check("projection.canonical_current",equal(history[0],"Canonical (orbit 196 (t - 6)) p L"),history[0]);
  let tail=history[7];for(let k=0;k<4;k++)tail=split(tail,"→")[1];
  check("projection.prefix_from_same_tail",equal(conjs(tail)[1],"columnSum g W 1 = 2 → ThreeZeroPrefix u L"),conjs(tail)[1]);
  const exit=conjs(defbody("UniformNineIncomingExitAt"));
  check("projection.exit_room",equal(exit[1],"j + 1 < N"),exit[1]);
  check("projection.exit_large",equal(exit[2],"10 ≤ u j"),exit[2]);
  check("projection.exit_strip",equal(exit[7],"∀ k, 4 ≤ k → k < j → u k = 9 ∧ carry u k = 1 ∧ backCarry u (N + 1) k = 1 ∧ ZeroNineIncomingAt p N k"),exit[7]);
  const par=conjs(defbody("UniformNineIncomingParity")),parArms=split(par[1],"∨"),even=conjs(parArms[0]),odd=conjs(parArms[1]);
  check("projection.even_guard",equal(even[0],"j % 2 = 0"),even[0]);
  check("projection.odd_guard",equal(odd[0],"j % 2 = 1"),odd[0]);
  for(const[idx,text]of [[4,"p j = 9"],[5,"carry p (j + 1) = 0"],[7,"backCarry p N (j + 1) = 1"]])check("projection.even."+idx,equal(even[idx],text),even[idx]);
  const sr=conjs(defbody("SmallReturn")),srArms=split(sr[2],"∨"),srFast=conjs(srArms[0]),srDelay=conjs(srArms[1]);
  check("projection.return_common",equal(sr[0],"carry u (j + 1) = 1")&&equal(sr[1],"backCarry u L (j + 1) = 0"),sr.slice(0,2));
  for(const[i,text]of ["u (j + 1) ≤ 8","carry u (j + 2) = 0"].entries())check("projection.return_fast."+i,equal(srFast[i],text),srFast[i]);
  for(const[i,text]of ["u (j + 1) = 9","carry u (j + 2) = 1","backCarry u L (j + 2) = 0","u (j + 2) ≤ 8","carry u (j + 3) = 0"].entries())check("projection.return_delayed."+i,equal(srDelay[i],text),srDelay[i]);
  const incomingArms=split(defbody("IncomingSmallReturn"),"∨"),inFast=conjs(incomingArms[0]),inDelay=conjs(incomingArms[1]);
  for(const[i,text]of ["u (j + 1) ≤ 8","p (j + 1) = u (j + 1) + 10","carry p (j + 2) = 1"].entries())check("projection.incoming_fast."+i,equal(inFast[i],text),inFast[i]);
  for(const[i,text]of ["u (j + 1) = 9","p (j + 1) = 9","carry p (j + 2) = 0","backCarry p N (j + 2) = 1","u (j + 2) ≤ 8","p (j + 2) = u (j + 2) + 10","carry p (j + 3) = 1"].entries())check("projection.incoming_delayed."+i,equal(inDelay[i],text),inDelay[i]);
  const residual=conjs(defbody("EvenResidual"));
  const desired=["r = j + 1 ∨ r = j + 2","u r ≤ 8","carry u r = 1","backCarry u (N + 1) r = 0","carry u (r + 1) = 0","p (r - 1) = 9","p r = u r + 10","carry p r = 0","backCarry p N r = 1","carry p (r + 1) = 1","2 * r < N","CorrectedResidual p u N r"];
  check("projection.residual_count",residual.length===12,residual.length);
  desired.forEach((x,i)=>check("projection.residual."+i,equal(residual[i],x),residual[i]));
  const finishTuple="exact ⟨hChoice, hSmall, hULow, hUBack, hUNext, hPrevious, hMatch, hQLow, hQBack, hQNext, hMid, hResidual⟩";
  check("projection.finish_tuple",norm(proof).includes(norm(finishTuple)),finishTuple);
  const corrected=conjs(defbody("CorrectedResidual").replace(/^let M := N - 2 \* r\s*/,""));
  check("contract.corrected_count",corrected.length===7,corrected.length);
  check("contract.corrected_outer",equal(corrected[4],"nextColumns (Crop p r) M 0 = u r + 1"),corrected[4]);
  check("contract.corrected_not_equal",equal(corrected[5],"nextColumns (Crop p r) M 0 ≠ u r"),corrected[5]);
  check("contract.corrected_interior",equal(corrected[6],"∀ i, 0 < i → i < M → nextColumns (Crop p r) M i = u (r + i)"),corrected[6]);

  const regions=[
    "obtain ⟨hExisting, p, L, hHistory, hBranch⟩ :=",
    "refine ⟨hExisting, p, L, hHistory, ?_⟩",
    "obtain ⟨a, N, j, hBefore, hIncomingReturn⟩ := hOld.2 hNine",
    "refine ⟨a, N, j, ⟨hBefore, hIncomingReturn⟩, ?_⟩",
    "rcases hIncomingR with ⟨hStrict, hIncomingPorts⟩",
    "rcases hFirst with ⟨ha, hGrow, hWidth, hMap, hIncoming, hExit, hGuarded⟩",
    "let u := columnSum p L",
    "let q := columnSum a N",
    "have hu : Admissible (N + 1) u := by simpa only [hWidth] using huL",
    "have hOuter : q 0 = 10 := hIncoming.1.1",
    "have hOne : u 1 = 7 := hPrefix.2.1",
    "have hTwoU : u 2 = 15 := hFifteen",
    "have hThreeU : u 3 = 9 := hNine",
    "simpa only [hWidth] using hSmallL",
    "rcases hExit with ⟨_, hExitRoom, hExitLower, _, _, _, _, hStrip, _, _⟩",
    "by_cases h2 : k = 2",
    "by_cases h3 : k = 3",
    "by_cases hkj : k < j",
    "by_cases hj : k = j",
    "have hk : k = j + 1 := by omega",
    "have hr : r = j + 2 := by omega",
    "rcases hEvenCase.2 with ⟨_, _, _, hPNine, hPLower, _, hPNextBack, _⟩",
    "rcases hSmallN with ⟨hULowOne, hUBackOne, hNow | hLater⟩",
    "refine ⟨j + 1, ?_⟩",
    "refine ⟨j + 2, ?_⟩",
    "have hNineLater := hIncomingLater.1",
    "have hSmallOne := hIncomingNow.1",
    "have hOdd := hOddCase.1"
  ];
  regions.forEach((s,i)=>check("proof.region."+i,norm(proof).includes(norm(s)),s));
  const arithmetic=[];
  const p=o=>Object.fromEntries(Object.entries(o).map(([k,v])=>[k,BigInt(v)]).filter(([,v])=>v!==0n));
  const plus=(...xs)=>{const z={};for(const x of xs)for(const[k,v]of Object.entries(x))z[k]=(z[k]||0n)+v;return Object.fromEntries(Object.entries(z).filter(([,v])=>v!==0n));};
  const mul=(n,x)=>Object.fromEntries(Object.entries(x).map(([k,v])=>[k,BigInt(n)*v]).filter(([,v])=>v!==0n));
  const same=(x,y)=>!Object.keys(plus(x,mul(-1,y))).length;
  const shown=x=>Object.fromEntries(Object.entries(x).map(([k,v])=>[k,v.toString()]));
  function cert(id,left,right,meaning){check("order."+id,same(left,right),{left:shown(left),right:shown(right),meaning});arithmetic.push({id,left:shown(left),right:shown(right),meaning});}
  const j=p({_:6,a:1}),rFast=plus(j,p({_:1})),rDelayed=plus(j,p({_:2}));
  cert("fast_room_gt_one",plus(rFast,p({_:-2})),p({_:5,a:1}),"j>=6 makes r=j+1>1.");
  cert("delayed_room_gt_one",plus(rDelayed,p({_:-2})),p({_:6,a:1}),"j>=6 makes r=j+2>1.");
  cert("fast_previous",plus(rFast,p({_:-1})),j,"For r=j+1, predecessor r-1 is exactly j.");
  cert("delayed_previous",plus(rDelayed,p({_:-1})),plus(j,p({_:1})),"For r=j+2, predecessor r-1 is exactly j+1.");
  cert("fast_next",plus(rFast,p({_:1})),plus(j,p({_:2})),"The supplied next carries at j+2 match r+1.");
  cert("delayed_next",plus(rDelayed,p({_:1})),plus(j,p({_:3})),"The supplied next carries at j+3 match r+1.");
  const k=plus(j,p({_:1,b:1})),r=plus(k,p({_:1,c:1}));
  cert("last_before_partition",plus(r,mul(-1,plus(j,p({_:2})))),p({b:1,c:1}),"After k>j and k<r<=j+2, natural b,c satisfy b+c<=0. Thus b=c=0, k=j+1 and r=j+2.");
  cert("mismatched_return",plus(p({x:1,_:-9}),p({_:8,x:-1})),p({_:-1}),"u=9 and u<=8 imply a zero equality plus a nonnegative slack equals -1. Both cross-matched return branches are excluded.");
  cert("odd_even",plus(p({parity:1}),p({parity:-1,_:1})),p({_:1}),"The equations parity=0 and parity=1 are incompatible; no new arithmetic classification is used.");
  cert("current_width",plus(p({N:1,_:1}),p({_:-1})),p({N:1}),"The stored N+1=L identity aligns both current admissibility and every current reflected carry.");
  check("order.partition_small_indices",proof.includes("by_cases h2 : k = 2")&&proof.includes("by_cases h3 : k = 3")&&proof.includes("by_cases hkj : k < j")&&proof.includes("by_cases hj : k = j"),{
    cases:["k=2: current U2=15","k=3: current U3=9","4<=k<j: retained nine strip","k=j: retained exit value>=10","j<k<r<=j+2: k=j+1,r=j+2, retained delayed U9"],
    meaning:"Exhaustive order partition on arbitrary natural indices, not enumeration of digit words."
  });
  check("contract.midpoint_called_first",proof.indexOf("have hMid :=")<proof.indexOf("have hResidual :="),"Full12 supplies2r<N before full10 is called.");
  check("contract.no_numeric_orbit_claim",!I.expected.added.includes("Canonical")&&!I.expected.added.includes("orbit"),"The appended object is the SAME folded residual, not an asserted new actual orbit occurrence.");
  check("contract.no_guard_added",!I.expected.added.includes("Guard")&&!I.expected.added.includes("Palindrome"),"No cropped guard or palindrome premise/conclusion is introduced.");

  const findings=[
    {id:"scope",status:"PASS",text:"Independent review of only the additive actual93fb original8 declaration and its imported audit. Direct386 authored this proof; Support388's adjacent work and prior169 review are disclosed."},
    {id:"callers",status:"PASS",text:"The exact original8 domain remains t,ell,W,d,e,g,hCommon,hK3. Six historical conditional branch inlets and the even/late conditional antecedents remain unchanged."},
    {id:"whole_parent",status:"PASS",text:"The exact2bf/a7a7 source and audit are recoverable by the literal inverse. The complete old branch and SAME witness payload are retained."},
    {id:"same_history",status:"PASS",text:"The current p,L and predecessor a,N,j are taken from the same retained parent. The crop never selects a new history or equates unrelated witnesses."},
    {id:"canonical",status:"PASS",text:"Canonical orbit196(t-6) p,L and orbit196(t-7) a,N supply the two admissible folded words. The exact N+1=L identity aligns current width and bounded predecessor map."},
    {id:"prefix",status:"PASS",text:"The same EarlierHistory tail supplies U1seven; U2fifteen and U3nine are retained antecedents. NineIncoming supplies predecessor outer10."},
    {id:"before_return",status:"PASS",text:"The helper covers every1<k<r by the exact2/3/nine-strip/exit/delayed-index order partition. No finite ancestry search or new tail completion is used."},
    {id:"fast",status:"PASS",text:"At r=j+1, the even parity record gives predecessor j9 and low/back at j+1=0/1. The matching immediate incoming arm supplies predecessor=U+10 and next lower1; all current small-return ports match."},
    {id:"delayed",status:"PASS",text:"At r=j+2, the matching delayed incoming arm supplies predecessor at r-1=9, current predecessor low/back0/1 and next lower1. The current return contributes its exact small/low/back/next-low ports."},
    {id:"branch_compatibility",status:"PASS",text:"The two mismatched small-return/incoming alternatives are impossible solely because the SAME U(j+1) would be both9 and<=8. Odd parity is excluded only by the retained even antecedent."},
    {id:"midpoint",status:"PASS_REUSED",text:"The full12 invocation passes all12 exact operands, including both admissibilities, the complete earlier lower bound and SAME predecessor current/previous coefficients. The imported169 proof supplies strict2r<N."},
    {id:"crop",status:"PASS_REUSED",text:"The full10 invocation uses that strict midpoint, the SAME growing predecessor and complete bounded map, and the inherited zero ordinary carry at the cut. No crop lemma is re-proved."},
    {id:"outer_boundary",status:"PASS",text:"The exact CorrectedResidual contract gives positive smaller width, admissibility, crop growth, outer U_r+1 and explicit inequality from U_r, with shifted equality only at0<i<N-2r."},
    {id:"ports_free",status:"PASS",text:"All twelve EvenResidual fields are assembled in order. No following reflected carry beyond the stated ports is fixed. Both r alternatives remain."},
    {id:"endpoints",status:"PASS_REUSED",text:"The existing core contract permits M=1; its interior statement is then empty. The actual adapter adds no unstated minimum crop width or boundary equality."},
    {id:"receipts",status:"PASS_REUSED",text:"Exact minimal169, incoming153, parity625 and interruption272 receipts are bound without replay. Original author pending labels are preserved and supplemented externally."},
    {id:"qualification",status:"PASS_SOURCE_ONLY",text:"This closes the previously open93fb additive source-review gap. It does not assert compilation, native admission, unconditional global closure, an actual cropped orbit or transfer of an E guard. Historical ancestor/native qualifications remain."},
    {id:"audit",status:"PASS_SOURCE_ONLY",text:"All8 imported audit arguments and the exact axiom query are inspected. No Lean or axiom-query execution occurs."}
  ];
  return {schema:"support388-actual-uniform-even-residual-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",reviewer:388,sourceAuthor:386,
    selected:{source:P.source,audit:P.audit,parent:P.parent,parentAudit:P.parent_audit},
    metrics:{checks:checks.length,findings:findings.length,sourceCalls:callCount,sourceOperands:operandCount,auditOperands:8,newOrderCertificates:arithmetic.length,native:0,oldSuiteReplay:0,sourceChanges:0,auditChanges:0},
    checks,calls,arithmetic,findings,fullType:sig.source_type,args:sig.names,added:outer(addition),reuse:I.reuse,scope:I.scope,execution:I.execution};
}

return reviewActualResidual(input);
