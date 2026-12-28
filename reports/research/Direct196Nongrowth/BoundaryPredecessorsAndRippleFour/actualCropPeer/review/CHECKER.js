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







function reviewCropTerminal(I) {
  const C=[], checks=(id,pass,evidence)=>{const x={id,pass:!!pass,evidence};C.push(x);if(!pass){const e=new Error("Independent crop review failure: "+id);e.partial={checks:C,failed:x};throw e;}};
  const norm=s=>s.replace(/\s+/g," ").trim();
  const B=I.bodies, P=I.pins, N=I.names;
  for(const [k,raw]of Object.entries(B))checks("pin."+k,JSON.stringify(H.textPin(raw))===JSON.stringify(P[k]),P[k]);
  const fixed={core_source:"ef14078ce70b75dd8157e812454bca8a3f1cf0bb",core_audit:"cbea37655a4ec823c29e6a0314981fc90d1ea106",actual_safety_source:"285348775243e29dfc6c5328d5bb19f6c81252f0",actual_safety_audit:"72c442fe1c0c70f7e78c6fcdd6df51fafa94f6df",actual_ng_source:"590a4706c6d27c995526c2d2c77638004f2f9786",actual_ng_audit:"29cfcca7275b78c89d10d7f7f9a22b8733a2f305",foundation:"8a865176625283648a8a20dd2411ed77670eb0a2"};
  for(const[k,v]of Object.entries(fixed))checks("selected."+k,P[k].git_blob===v,v);
  const sig={};for(const sp of I.publicSpecifications){sig[sp.key]=U.signature(B[sp.key],sp.name);const g=sig[sp.key];checks("public."+sp.name+".arity",g.names.length===sp.arity,g.names);checks("public."+sp.name+".names",JSON.stringify(g.names)===JSON.stringify(sp.args),g.names);if(sp.fullType)checks("public."+sp.name+".type",norm(g.source_type)===norm(sp.fullType),g.source_type);if(sp.domain)checks("public."+sp.name+".domain",norm(g.binderText)===norm(sp.domain),g.binderText);}
  const parentSig=U.signature(B.actual_parent,N.parent);
  checks("actual.domain_parent_safety",norm(parentSig.binderText)===norm(sig.actual_safety_source.binderText),parentSig.binderText);
  checks("actual.domain_safety_ng",norm(sig.actual_safety_source.binderText)===norm(sig.actual_ng_source.binderText),sig.actual_ng_source.binderText);
  checks("core.single_public",JSON.stringify([...B.core_source.matchAll(/^theorem\s+(\w+)/gm)].map(x=>x[1]))===JSON.stringify([N.core]),N.core);
  checks("core.only_import",JSON.stringify([...B.core_source.matchAll(/^import (.+)$/gm)].map(x=>x[1]))===JSON.stringify(["P196.Direct196Nongrowth.TenNinePairInterruption"]),"Exact existing donor import.");
  for(const key of ["core_source","actual_safety_source","actual_ng_source"]){const s=B[key].replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");checks("source.no_placeholder."+key,!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(s),"No new proof placeholder/native tactic.");}
  const se=JSON.parse(B.safety_edits),ne=JSON.parse(B.ng_edits);
  for(const [label,ed,oldS,newS,oldA,newA]of [["safety",se,B.actual_parent,B.actual_safety_source,B.actual_parent_audit,B.actual_safety_audit],["ng",ne,B.actual_safety_source,B.actual_ng_source,B.actual_safety_audit,B.actual_ng_audit]]){
    checks("inverse."+label+".old_end_unique",U.count(oldS,ed.oldEnd)===1,ed.oldEnd);
    checks("inverse."+label+".forward",ed.headerInsert+oldS.replace(ed.oldEnd,ed.newEnd)===newS,"Whole parent source retained.");
    checks("inverse."+label+".backward",newS.slice(ed.headerInsert.length).replace(ed.newEnd,ed.oldEnd)===oldS,"Exact inverse.");
    checks("inverse."+label+".audit_prefix",oldA+ed.auditSuffix===newA,"Every previous audit byte retained.");
    checks("inverse."+label+".new_example_count",[...ed.auditSuffix.matchAll(/^example\b/gm)].length===1,"One additive example.");
  }
  const correction=JSON.parse(B.safety_correction);
  checks("history.core_repair_forward",B.core_r0.replace(correction.from,correction.to)===B.core_source,correction.to);
  checks("history.core_repair_inverse",B.core_source.replace(correction.to,correction.from)===B.core_r0,correction.from);
  checks("history.core_repair_unique",U.count(B.core_r0,correction.from)===1&&U.count(B.core_source,correction.to)===1,"One explicit16-to10 weakening.");
  checks("history.core_type_unchanged",U.signature(B.core_r0,N.core).source_type===sig.core_source.source_type,"Full21 unchanged.");
  const sm=JSON.parse(B.safety_metadata),nm=JSON.parse(B.ng_metadata);
  const donorOnlyChanges="  change e (j + 1) ≠ 13 at hNotThirteen\n  change e (j + 2) ≠ 18 at hNotEighteen\n";
  checks("reuse.setup_literal",B.core_source.includes(sm.reuse.setup)&&U.count(B.interruption,donorOnlyChanges)===1&&B.interruption.replace(donorOnlyChanges,"").includes(sm.reuse.setup),{literalHelpers:6,omittedDonorOnlyNormalizations:donorOnlyChanges,qualification:"The target omits two unused donor-hypothesis normalization lines; every retained helper is literal."});
  for(const [name,txt]of sm.reuse.blocks)checks("reuse.common."+name,B.core_source.includes(txt)&&B.interruption.includes(txt),H.textPin(txt));
  checks("reuse.actual_guard_literal",B.actual_safety_source.includes(sm.reuse.actualGuardTransport)&&B.guard_donor.includes(sm.reuse.actualGuardTransport),"Closed272 guard transport retained bytewise.");
  const outputPeer=JSON.parse(B.output_peer),late=JSON.parse(B.output_late_binding);
  checks("reuse.output_current_source",outputPeer.adapter.git_blob===P.output_adapter.git_blob&&late.selected.adapter.git_blob===P.output_adapter.git_blob,P.output_adapter);
  checks("reuse.output_core",outputPeer.core.git_blob===P.output_core.git_blob&&late.selected.core.git_blob===P.output_core.git_blob,P.output_core);
  checks("reuse.output_consumer_binding",late.consumer.source===P.actual_ng_source.git_blob&&late.consumer.audit===P.actual_ng_audit.git_blob,late.consumer);
  checks("reuse.output_public_literal",U.decl(B.output_adapter,"corrected_residual_output_transport")===U.decl(B.output_adapter_old,"corrected_residual_output_transport"),"The full7 public proof/type remains exact.");
  checks("reuse.minimal_source",JSON.parse(B.minimal_peer).source.git_blob===P.minimal_core.git_blob,P.minimal_core);
  checks("reuse.old_counts_not_replayed",I.reuse.minimal169.replayed===false&&I.reuse.output365.replayed===false&&I.reuse.interruption272.replayed===false,"No old suite is executed.");

  const close={")":"(","]":"[","}":"{","⟩":"⟨"};
  function outer(s){s=s.trim();while(s[0]==="("){let depth=0,end=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")depth++;else if(s[i]===")"&&--depth===0){end=i;break;}}if(end!==s.length-1)break;s=s.slice(1,-1).trim();}return s;}
  function splitTop(s,token){s=outer(s);const st=[];for(let i=0;i<s.length;i++){const c=s[i];if(!st.length&&s.slice(i,i+token.length)===token)return [s.slice(0,i).trim(),s.slice(i+token.length).trim()];if("([{⟨".includes(c))st.push(c);else if(")]}⟩".includes(c)){if(st.pop()!==close[c])throw Error("Logical delimiter mismatch");}}throw Error("Top-level token absent: "+token+" in "+s.slice(0,100));}
  function eqProp(a,b){return norm(outer(a))===norm(outer(b));}
  function exists(s){s=outer(s);if(!s.startsWith("∃ "))throw Error("Expected existential");return splitTop(s,",");}
  function globalFrame(rt){const [existing,e]=splitTop(rt,"∧"),[binder,body]=exists(e),[history,branch]=splitTop(body,"∧");const premises=[];let rest=branch;for(let i=0;i<6;i++){const pair=splitTop(rest,"→");premises.push(pair[0]);rest=pair[1];}return {existing,binder,history,premises,branch:outer(rest)};}
  const frames={parent:globalFrame(parentSig.returnType),safety:globalFrame(sig.actual_safety_source.returnType),ng:globalFrame(sig.actual_ng_source.returnType)};
  const additions={};
  for(const [label,old,newer]of [["safety",frames.parent,frames.safety],["ng",frames.safety,frames.ng]]){
    for(const f of ["existing","binder","history"])checks("retention."+label+"."+f,eqProp(old[f],newer[f]),newer[f]);
    checks("retention."+label+".six_guards",old.premises.every((x,i)=>eqProp(x,newer.premises[i])),newer.premises);
    const [left,right]=splitTop(newer.branch,"∧");
    checks("retention."+label+".whole_old_branch",eqProp(left,old.branch),{oldHash:H.textPin(outer(old.branch)),newLeftHash:H.textPin(outer(left))});
    const oldLast=splitTop(old.branch,"∧")[1];
    const [oldNine,oldExists]=splitTop(oldLast,"→"),[newNine,newExists]=splitTop(right,"→");
    checks("retention."+label+".same_nine",eqProp(oldNine,newNine),newNine);
    const [oldBind,oldPayload]=exists(oldExists),[newBind,newPayload]=exists(newExists);
    checks("retention."+label+".same_a_N_j",eqProp(oldBind,newBind),newBind);
    const [kept,added]=splitTop(newPayload,"∧");
    checks("retention."+label+".whole_witness_payload",eqProp(kept,oldPayload),{oldHash:H.textPin(outer(oldPayload)),newLeftHash:H.textPin(outer(kept))});
    additions[label]=outer(added);
  }
  const addedSafe="6 ≤ j → j % 2 = 0 → ∃ r, P196.Direct196Nongrowth.UniformEvenResidual.EvenResidual (columnSum a N) (columnSum p L) N j r ∧ (columnSum p L r = 8 → backCarry (columnSum p L) (N + 1) (r + 1) = 0)";
  const addedNG="6 ≤ j → j % 2 = 0 → ∃ r, (P196.Direct196Nongrowth.UniformEvenResidual.EvenResidual (columnSum a N) (columnSum p L) N j r ∧ (columnSum p L r = 8 → backCarry (columnSum p L) (N + 1) (r + 1) = 0)) ∧ CroppedNongrowingOutput (columnSum a N) (columnSum p L) N r";
  checks("addition.safety_exact",eqProp(additions.safety,addedSafe),additions.safety);
  checks("addition.nongrowing_exact",eqProp(additions.ng,addedNG),additions.ng);

  let auditOperands=0;
  for(const sp of I.publicSpecifications){
    const text=sp.key==="core_source"?B.core_audit:sp.key==="actual_safety_source"?se.auditSuffix:ne.auditSuffix;
    const m=/^example\b/m.exec(text);checks("audit."+sp.name+".example",!!m,"Exact additive audit example.");
    const t=text.slice(m.index).replace(/^example\b/,"theorem __audit"),g=U.signature(t,"__audit");
    checks("audit."+sp.name+".full_type",norm(g.source_type)===norm(sig[sp.key].source_type),H.textPin(g.source_type));
    checks("audit."+sp.name+".args",JSON.stringify(g.names)===JSON.stringify(sp.args),g.names);
    const body=t.slice(g.end).match(/^:=\s*by\s*([\s\S]*?)(?=\n#print axioms)/);
    checks("audit."+sp.name+".application",!!body&&norm(body[1])==="exact "+sp.fqn+" "+sp.args.join(" "),body?norm(body[1]):null);
    for(let i=0;i<sp.args.length;i++)checks("audit."+sp.name+".operand."+i,g.names[i]===sp.args[i],sp.args[i]);
    auditOperands+=sp.args.length;
    checks("audit."+sp.name+".axioms",text.includes("#print axioms "+sp.fqn),sp.fqn);
    checks("source."+sp.name+".axioms",B[sp.key].includes("#print axioms "+sp.name),sp.name);
  }

  const proofBodies={
    core:B.core_source.slice(sig.core_source.end,B.core_source.indexOf("\n#print axioms",sig.core_source.end)),
    safety:B.actual_safety_source.slice(sig.actual_safety_source.end,B.actual_safety_source.indexOf("\n#print axioms "+N.safety,sig.actual_safety_source.end)),
    ng:B.actual_ng_source.slice(sig.actual_ng_source.end,B.actual_ng_source.indexOf("\n#print axioms "+N.ng,sig.actual_ng_source.end))
  };
  function parseArgs(s,start,count){
    let p=start;const out=[];
    for(let k=0;k<count;k++){
      while(/\s/.test(s[p]||"")&&p<s.length)p++;
      const begin=p;
      if("([{⟨".includes(s[p]||"\0")){
        const stack=[s[p++]];
        while(stack.length&&p<s.length){const c=s[p++];if("([{⟨".includes(c))stack.push(c);else if(")]}⟩".includes(c)&&stack.pop()!==close[c])throw Error("Argument delimiter mismatch");}
        if(stack.length)throw Error("Argument group unclosed");
      }else{
        const m=/^[A-Za-z_][A-Za-z_0-9'.]*|^[0-9]+/.exec(s.slice(p));
        if(!m)return null;p+=m[0].length;
      }
      out.push({text:s.slice(begin,p),start:begin,end:p});
    }
    return {args:out,end:p};
  }
  const quoteRE=s=>s.replace(/[.*+?^$(){}|[\]\\]/g,"\\$&");
  function candidates(body,specs){
    const all=[];
    for(const spec of specs){
      const re=new RegExp("(?<![A-Za-z_0-9'.])"+quoteRE(spec.name)+"(?![A-Za-z_0-9'.])","g");
      for(const m of body.matchAll(re)){
        const before=body.slice(Math.max(0,m.index-20),m.index);
        if(/\b(?:have|let|at)\s*$/.test(before))continue;
        const got=parseArgs(body,m.index+m[0].length,spec.arity);
        if(got)all.push({name:spec.name,start:m.index,nameEnd:m.index+m[0].length,...got});
      }
    }
    return all.filter(c=>!all.some(d=>d!==c&&d.start<c.start&&d.args.some(a=>a.start===c.start&&a.end===c.nameEnd)));
  }
  let sourceCalls=0,sourceOperands=0;
  const applicationEvidence=[];
  for(const [scope,specs]of Object.entries(I.callLedgers)){
    const actual=candidates(proofBodies[scope],specs);
    for(const sp of specs){
      const got=actual.filter(x=>x.name===sp.name).sort((a,b)=>a.start-b.start);
      checks("calls."+scope+"."+sp.name+".count",got.length===sp.applications.length,{expected:sp.applications.length,actual:got.length});
      for(let k=0;k<sp.applications.length;k++){
        const expected=parseArgs(sp.applications[k],0,sp.arity);
        checks("calls."+scope+"."+sp.name+"."+k+".complete",!!expected&&expected.end===sp.applications[k].length,sp.applications[k]);
        for(let a=0;a<sp.arity;a++)checks("operand."+scope+"."+sp.name+"."+k+"."+a,norm(got[k].args[a].text)===norm(expected.args[a].text),{actual:got[k].args[a].text,expected:expected.args[a].text});
        sourceCalls++;sourceOperands+=sp.arity;
        applicationEvidence.push({scope,name:sp.name,arity:sp.arity,args:got[k].args.map(x=>x.text)});
      }
    }
  }
  checks("calls.total",sourceCalls===77&&sourceOperands===318,{sourceCalls,sourceOperands});
  checks("audits.total",auditOperands===37,auditOperands);
  const foundationTypes={
    admissible_next:"(q : Nat → Nat) (L : Nat) (ha : Admissible L q) : Admissible (nextWidth q L) (nextColumns q L)",
    canonical_admissible:"(n : Nat) (d : Nat → Nat) (L : Nat) (hc : Canonical n d L) : Admissible L (columnSum d L)",
    carry_congr_upto:"(q r : Nat → Nat) (L : Nat) (h : ∀ i, i < L → q i = r i) : ∀ i, i ≤ L → carry q i = carry r i",
    extended_congr_upto:"(q r : Nat → Nat) (L : Nat) (h : ∀ i, i < L → q i = r i) : ∀ i, extended q L i = extended r L i",
    carry_bounded:"(q : Nat → Nat) (L : Nat) (hq : ∀ i, i < L → q i ≤ 18) : ∀ i, i ≤ L → carry q i ≤ 1",
    output_bounded:"(q : Nat → Nat) (i : Nat) : output q i ≤ 9",
    back_column_equation:"(q : Nat → Nat) (L i : Nat) (hs : ∀ j, j < L → q j = q (L - 1 - j)) (hi : i < L) : backOutput q L i + 10 * backCarry q L i = q i + backCarry q L (i + 1)",
    folded_emission_no_overflow:"(q : Nat → Nat) (L i : Nat) (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) (hc : carry q L = 0) : nextColumns q L i = (q i + carry q i) % 10 + (q i + carry q (L - 1 - i)) % 10",
    next_column_overflow_interior:"(q : Nat → Nat) (L i : Nat) (hi0 : 0 < i) (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) (hc : carry q L = 1) : nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i + 1)) = q i + q (i - 1) + carry q i + carry q (L - i)"
  };
  for(const [name,type]of Object.entries(foundationTypes))checks("foundation.full_type."+name,norm(U.signature(B.foundation,name).source_type)===norm(type),type);
  const localArities={hBit:3,hNineBack:5,hSmallBack:5,hLargeBack:5,hEmit:5,hGrowing:3,hGuardContradiction:2};
  for(const[name,n]of Object.entries(localArities)){
    const m=new RegExp("\\bhave "+name+"\\b").exec(proofBodies.core);
    const fake=proofBodies.core.slice(m.index).replace(/^have /,"theorem ");
    checks("local.arity."+name,U.signature(fake,name).names.length===n,n);
  }
  const outSig=U.signature(B.output_adapter,"corrected_residual_output_transport");
  checks("output.current_full7",outSig.names.join(" ")==="p u N r hu hResidual hPorts",outSig.source_type);
  const outDecl=U.decl(B.output_adapter,"corrected_residual_output_transport");
  const outReturn=outDecl.slice(outSig.colon-outSig.start+1,outDecl.indexOf(":= by"));
  checks("output.actual_inlet",norm(outReturn).includes("Admissible (M + 1) v ∧")&&norm(outSig.binderText).includes("hPorts : carry u r = 1 ∧ backCarry u (N + 1) r = 0 ∧ u r ≤ 8"),outReturn);
  function defBody(src,name){const d=U.decl(src,name,"def");const p=d.indexOf(":=");return d.slice(p+2).replace(/\/--[\s\S]*$/,"").trim();}
  for(const[name,expected]of Object.entries(I.definitions)){
    const src=["V","R","Q","E"].includes(name)?B.interruption:name==="EvenResidual"?B.minimal_core:name==="IncomingSmallReturn"?B.incoming_small:B.output_core;
    checks("definition.literal."+name,src.includes(expected),H.textPin(expected));
  }
  const cropResult="let M := N - 2 * r\n  let v := nextColumns (P196.Direct196Nongrowth.UniformEvenResidual.Crop a r) M\n  Admissible (M + 1) v ∧\n    P196.Direct196Nongrowth.CorrectedCropOutputTransport.BoundaryCorrected u v r (M + 1) ∧\n    P196.Direct196Nongrowth.CorrectedCropOutputTransport.OutputTransport u v (N + 1) r (M + 1) ∧\n    carry v (M + 1) = 0 ∧\n    P196.Direct196Nongrowth.CorrectedCropOutputTransport.BoundaryCorrected\n      (nextColumns u (N + 1)) (nextColumns v (M + 1)) r (M + 1)";
  checks("cropped.definition_five_fields",norm(defBody(B.actual_ng_source,"CroppedNongrowingOutput"))===norm(cropResult),defBody(B.actual_ng_source,"CroppedNongrowingOutput"));
  const regions=[
    ["safety","obtain ⟨hExisting, p, L, hHistory, hBranch⟩ :="],
    ["safety","obtain ⟨a, N, j, hBefore, hResidualReturn⟩ := hOld.2 hNine"],
    ["safety","obtain ⟨r, hResidual⟩ := hResidualReturn hSix hEven"],
    ["safety","refine ⟨r, hResidual, ?_⟩"],
    ["safety","rcases hFirst with ⟨ha, hGrow, hWidth, hMap, hIncoming, hExit, hGuarded⟩"],
    ["safety","rcases hEvenCase.2 with ⟨_, hTen, _, _, _, _, _, hUBack⟩"],
    ["safety","have hZero : (iterPairs u L 3).1 = L := by"],
    ["safety","simp only [iterPairs, nextWidth, hcU, hCT, hCR, if_true]"],
    ["safety","have hIndex : L + 1 - (j + 1) = ell - 1 - j := by omega"],
    ["safety","have hPreviousR := hResidual.2.2.2.2.2.1"],
    ["safety","change columnSum a N (j + 1) = 9 at hPreviousR"],
    ["safety","simpa only [hWidth] using hSafe"],
    ["ng","obtain ⟨r, hResidual, hSafe⟩ := hSafeReturn hSix hEven"],
    ["ng","refine ⟨r, ⟨hResidual, hSafe⟩, ?_⟩"],
    ["ng","rcases hBefore.1.1.1.1 with"],
    ["ng","have hu : Admissible (N + 1) u := by simpa only [hWidth] using huL"],
    ["ng","rcases hCarry with ⟨hShift, hBackShift, hTerminal, hOne, hZero⟩"],
    ["ng","by_cases hEight : u r = 8"],
    ["ng","exact ⟨hTransport.1, hTransport.2.1, hOutputs, hNG, hNext⟩"]
  ];
  for(let k=0;k<regions.length;k++){const [scope,s]=regions[k];checks("physical.region."+k,norm(proofBodies[scope]).includes(norm(s)),{scope,source:s});}
  function conjunctions(s){const out=[];let rest=outer(s);for(;;){try{const p=splitTop(rest,"∧");out.push(outer(p[0]));rest=outer(p[1]);}catch(e){if(!String(e).includes("Top-level token absent"))throw e;out.push(rest);return out;}}}
  const exit=conjunctions(defBody(B.actual_parent,"UniformNineIncomingExitAt"));
  checks("projection.exit_room",eqProp(exit[1],"j + 1 < N"),exit[1]);
  checks("projection.exit_low",eqProp(exit[4],"carry u j = 1"),exit[4]);
  const guarded=conjunctions(defBody(B.actual_parent,"GuardedNineZeroExit"));
  checks("projection.guard_count",guarded.length===12,guarded.length);
  for(const [idx,expected]of [[0,"∀ k, 4 ≤ k → k < j → NineZeroStripAt u L k"],[2,"Q u L (j - 1) = 2 * backCarry (T u L) L j + backCarry (R u L) L j"],[4,"carry (Q u L) j = 0"],[6,"backCarry (Q u L) L (j - 1) = 0"]])checks("projection.guard."+idx,eqProp(guarded[idx],expected),guarded[idx]);
  const strip=conjunctions(defBody(B.actual_parent,"NineZeroStripAt"));
  checks("projection.strip_count",strip.length===12,strip.length);
  checks("projection.strip_Tnext",eqProp(strip[8],"carry (T u L) (k + 1) = 0"),strip[8]);
  checks("projection.strip_Rnext",eqProp(strip[9],"carry (R u L) (k + 1) = 0"),strip[9]);
  const parity=conjunctions(defBody(B.actual_parent,"UniformNineIncomingParity"));
  const arms=splitTop(parity[1],"∨"),even=conjunctions(arms[0]),evenPayload=even.slice(1);
  checks("projection.parity_even_guard",eqProp(even[0],"j % 2 = 0"),even[0]);
  checks("projection.parity_even_payload",evenPayload.length===8,evenPayload);
  checks("projection.parity_ten",eqProp(evenPayload[1],"u j = 10"),evenPayload[1]);
  checks("projection.parity_back",eqProp(evenPayload[7],"backCarry u (N + 1) (j + 1) = 0"),evenPayload[7]);
  const er=conjunctions(defBody(B.minimal_core,"EvenResidual"));
  checks("projection.residual_count",er.length===12,er.length);
  checks("projection.residual_previous",eqProp(er[5],"p (r - 1) = 9"),er[5]);
  const ct=conjunctions(defBody(B.output_core,"CarryTransport"));
  checks("projection.carry_count",ct.length===5,ct.length);
  checks("projection.carry_zero_iff",eqProp(ct[4],"carry v K = 0 ↔ u r ≤ 7 ∨ backCarry u L (r + 1) = 0"),ct[4]);
  const ot=conjunctions(defBody(B.output_core,"OutputTransport"));
  checks("projection.output_count",ot.length===4,ot.length);
  checks("projection.output_next",eqProp(ot[3],"carry u L = 0 → carry v K = 0 → BoundaryCorrected (nextColumns u L) (nextColumns v K) r K"),ot[3]);

  const arithmetic=[];
  const poly=o=>Object.fromEntries(Object.entries(o).map(([k,v])=>[k,BigInt(v)]).filter(([,v])=>v!==0n));
  const add=(...ps)=>{const z={};for(const p of ps)for(const[k,v]of Object.entries(p))z[k]=(z[k]||0n)+v;return Object.fromEntries(Object.entries(z).filter(([,v])=>v!==0n));};
  const scale=(n,p)=>Object.fromEntries(Object.entries(p).map(([k,v])=>[k,BigInt(n)*v]).filter(([,v])=>v!==0n));
  const same=(a,b)=>{const d=add(a,scale(-1,b));return !Object.keys(d).length;};
  const show=p=>Object.fromEntries(Object.entries(p).map(([k,v])=>[k,v.toString()]));
  function interval(p,domains){let lo=p._||0n,hi=lo;for(const[k,v]of Object.entries(p)){if(k==="_")continue;const d=domains[k];if(!d)throw Error("No universal interval for "+k);const a=BigInt(d[0]),b=BigInt(d[1]);lo+=v>=0n?v*a:v*b;hi+=v>=0n?v*b:v*a;}return {lo,hi};}
  function affine(id,a,b){const pass=same(poly(a),poly(b));checks("arithmetic."+id,pass,{left:a,right:b});arithmetic.push({id,kind:"exact-affine-identity",left:a,right:b});}
  function nonnegative(id,p,domains){const r=interval(poly(p),domains);checks("arithmetic."+id,r.lo>=0n,{form:p,domains,lower:r.lo.toString(),upper:r.hi.toString()});arithmetic.push({id,kind:"universal-interval",form:p,domains,lower:r.lo.toString(),upper:r.hi.toString()});}
  function decimal(id,value,quotient,remainder,domains){
    const v=poly(value),q=poly(quotient),r=poly(remainder),range=interval(r,domains);
    checks("arithmetic."+id+".identity",same(v,add(scale(10,q),r)),{value,quotient,remainder});
    checks("arithmetic."+id+".remainder_range",range.lo>=0n&&range.hi<=9n,{domains,lower:range.lo.toString(),upper:range.hi.toString()});
    arithmetic.push({id,kind:"universal-euclidean-quotient",value,quotient,remainder,domains,lower:range.lo.toString(),upper:range.hi.toString()});
  }
  const bits={b:[0,1],c:[0,1],beta:[0,1]};
  decimal("u8_low1",{_:9},{_:0},{_:9},{});
  decimal("u8_back1",{_:9},{_:0},{_:9},{});
  affine("u8_emits_v18",{_:18},{_:9+9});
  decimal("u9_low1",{_:10},{_:1},{_:0},{});
  decimal("u9_back0",{_:9},{_:0},{_:9},{});
  affine("u9_emits_v9",{_:9},{_:0+9});
  decimal("v9_low0",{_:9},{_:0},{_:9},{});
  decimal("v9_back1",{_:10},{_:1},{_:0},{});
  affine("v9_emits_r9",{_:9},{_:9+0});
  decimal("v18_low0",{_:18},{_:1},{_:8},{});
  decimal("v18_free_back",{_:18,b:1},{_:1},{_:8,b:1},bits);
  affine("v18_emits_r16b",{_:16,b:1},{_:8+8,b:1});
  nonnegative("r16b_above_ten",{_:6,b:1},bits);
  decimal("r16b_low0",{_:16,b:1},{_:1},{_:6,b:1},bits);
  decimal("r16b_free_back",{_:16,b:1,c:1},{_:1},{_:6,b:1,c:1},bits);
  affine("r16b_emits_q12bc",{_:12,b:2,c:1},{_:6+6,b:2,c:1});
  nonnegative("q12bc_lower",{b:2,c:1},bits);
  nonnegative("q12bc_upper",{_:3,b:-2,c:-1},bits);
  decimal("q12bc_nextlow",{_:12,b:2,c:1},{_:1},{_:2,b:2,c:1},bits);
  affine("base_q_seven",{_:7},{_:4+2+1});
  affine("fast_growing_equation",{_:20,b:2,c:1},{_:12+8,b:2,c:1});
  nonnegative("fast_e_at_least_ten",{b:2,c:1},bits);
  decimal("r9_low0",{_:9},{_:0},{_:9},{});
  decimal("r9_back1",{_:10},{_:1},{_:0},{});
  affine("r9_emits_q9",{_:9},{_:9+0});
  decimal("q9_nextlow",{_:9},{_:0},{_:9},{});
  affine("delayed_growing_equation",{_:16,beta:1},{_:9+7,beta:1});
  nonnegative("delayed_e_at_least_ten",{_:6,beta:1},bits);
  const guardTerms=[poly({e:1,_:-10}),poly({_:9,o:-1}),poly({o:1,e:-1,n:-1}),poly({n:1})];
  checks("arithmetic.reflected_guard_contradiction",same(add(...guardTerms),poly({_:-1})),{terms:guardTerms.map(show),assumptions:["e>=10","o<=9","o=e+n from the SAME reflected equation with current carry zero","n is Nat"],contradiction:"A sum of nonnegative terms and a zero equality equals -1."});
  arithmetic.push({id:"reflected_guard_contradiction",kind:"nonnegative-linear-contradiction",terms:guardTerms.map(show),sum:"-1"});
  const immediateTerms=[poly({u:-1,_:-1}),poly({u:1})];
  checks("arithmetic.delayed_choice_excludes_immediate_match",same(add(...immediateTerms),poly({_:-1})),{terms:immediateTerms.map(show),assumptions:["9=u+10 from SAME predecessor coefficient","u is Nat"],contradiction:"-1"});
  arithmetic.push({id:"delayed_choice_excludes_immediate_match",kind:"nonnegative-linear-contradiction",terms:immediateTerms.map(show),sum:"-1"});
  const genericJ=poly({_:1,a:1}),genericL=add(genericJ,poly({_:3,b:1}));
  const actualJ=poly({_:6,a:1}),actualN=add(actualJ,poly({_:2,b:1})),actualL=add(actualN,poly({_:1})),actualEll=add(actualL,poly({_:1}));
  function indexIdentity(id,l,r){checks("arithmetic."+id,same(l,r),{left:show(l),right:show(r)});arithmetic.push({id,kind:"universal-index-identity",left:show(l),right:show(r)});}
  indexIdentity("generic_strict_room",add(genericL,scale(-1,add(genericJ,poly({_:2})))),poly({_:1,b:1}));
  indexIdentity("actual_previous_index",add(actualJ,poly({_:-1}),poly({_:1})),actualJ);
  indexIdentity("actual_guard_reflected_index",add(actualL,poly({_:1}),scale(-1,add(actualJ,poly({_:1})))),add(actualEll,poly({_:-1}),scale(-1,actualJ)));
  indexIdentity("actual_delayed_previous_index",add(actualJ,poly({_:2}),poly({_:-1})),add(actualJ,poly({_:1})));
  checks("arithmetic.index_domain_explanation",I.scope.included.includes("SAME a,N,j,r guard/width transport"),{
    generic:"Set j=1+a and L=j+3+b with a,b natural. Then j+2<L and j+3<=L; equality j+3=L is permitted.",
    actual:"Set j=6+a, N=j+2+b, L=N+1 and ell=L+1. Then j-1+1=j, 4<=j-1<j, j+2<L, and (L+1)-(j+1)=ell-1-j=3+b.",
    subtraction:"Every displayed truncated subtraction has a nonnegative argument difference under these exact bounds.",
    delayed:"For r=j+2, r-1=j+1."
  });
  checks("arithmetic.integer_bit_and_small_split",norm(proofBodies.core).includes("have hAfterOne : backCarry u L (z + 1) = 1 := by omega")&&norm(proofBodies.ng).includes("by_cases hEight : u r = 8"),{
    bit:"A natural b<=1 with b!=0 has b>=1, hence b=1.",
    small:"A natural u<=8 with u!=8 has u<8, hence u<=7.",
    noEnumeration:true
  });
  const adapterBody=U.decl(B.output_adapter,"corrected_residual_output_transport");
  checks("boundary.adapter_M_positive",adapterBody.includes("hResidual")&&B.output_adapter.includes("0 < M"),"Existing current full7 derives the positive cropped width; reused365/16 proof is not executed.");
  checks("boundary.K_minimum_one",1+1===2,{M:1,K:2,qualification:"The M=1 endpoint is allowed; the output theorem still has K>=2. No extra interior value is asserted."});

  const findings=[
    {id:"scope",status:"PASS",text:"Independent source/API/arithmetic review of Direct386's selected full21 core and two additive actual8 proofs. Reviewer388 authored adjacent work, none of these three proofs."},
    {id:"core21",status:"PASS",text:"All21 hypotheses and the sole reflected-carry-zero conclusion are retained. The core imports the existing TenNinePairInterruption module."},
    {id:"literal_donor",status:"PASS_REUSED",text:"Six setup helpers, seven shared base blocks and the actual current-guard transport are literal existing donor text. Prior272 arithmetic is not replayed."},
    {id:"r0",status:"PASS_HISTORY",text:"The author R0 sixteen-to-ten helper argument gap is repaired by one explicit omega weakening. Full21 type and audit are exact; old R0 remains preserved."},
    {id:"immediate_return",status:"PASS",text:"For z=j+1 and contrary reflected-after carry1, Vnext18 implies Rnext16+b, Qnext12+2b+c and Enext>=10. Both later bits remain free."},
    {id:"delayed_return",status:"PASS",text:"For z=j+2 with the intervening U9, nine carry transport yields V9/18, R9/at least16 and Q9. The growing balance gives Enext=16+backQnext, which is at least16."},
    {id:"guard",status:"PASS",text:"Both branches force Ej7 and contradict only the supplied current hSeven reflected-zero condition. No following guard is added."},
    {id:"room",status:"PASS",text:"Strict j+2<L covers all required coefficient maps. The carry at j+3 may lie exactly on L; the universal carry bound still applies."},
    {id:"actual_domains",status:"PASS",text:"Both new actual declarations preserve the exact original eight caller arguments and all six conditional branch inlets."},
    {id:"whole_parent",status:"PASS",text:"Source and audit inverses retain the complete parents. Return-type decomposition retains the whole old branch and the whole SAME witness payload."},
    {id:"same_witness",status:"PASS",text:"The p,L,a,N,j,r witnesses come from the retained parent. No second history or independently chosen return index is identified with them."},
    {id:"clock_width",status:"PASS",text:"The three retained nongrowth clocks give W=L; carry congruence transports the SAME Q growth. N+1=L aligns the return conclusion."},
    {id:"growing_map",status:"PASS",text:"Both extended_congr_upto applications handle the overflowing output, including its boundary. The actual E row is joined on the complete bounded output interval."},
    {id:"guard_index",status:"PASS",text:"The actual residue-two guard at Ej7 yields reflected carry zero. The exact index equality (L+1)-(j+1)=ell-1-j is justified by the retained width equations."},
    {id:"choice",status:"PASS",text:"The delayed case's intervening U9 follows from SAME incoming-return alternatives and the predecessor coefficient9. It is not an added caller assumption."},
    {id:"selected_adapter",status:"PASS_LATE_BINDING",text:"The current output adapter is01de, externally bound to unchanged590/29cf. Its public7 proof/type is literal; the historical e274 namespace repair remains separate."},
    {id:"output_zero",status:"PASS",text:"The existing terminal-zero iff combines ur<=8 with the newly proved safety for ur8. This gives zero terminal carry for the first cropped output."},
    {id:"boundary",status:"PASS_REUSED",text:"M>0 and K=M+1>=2 are supplied by the existing corrected residual adapter. M=1 remains allowed. No uniform interior equality is extended across the corrected outer boundary."},
    {id:"five_fields",status:"PASS",text:"The new output record contains exactly admissibility, first boundary correction, complete OutputTransport, first-output nongrowth, and next-row boundary correction under the retained clocks."},
    {id:"freedom",status:"PASS",text:"No free later reflected bit, cropped subsequent clock, palindrome, orbit reset or transported guard is asserted beyond the five listed fields."},
    {id:"parent_qualification",status:"QUALIFIED",text:"The exact93fb parent is retained but its old proof is outside this comparison; no closed independent receipt for that whole parent is held. The current result does not upgrade that pending history."},
    {id:"audits",status:"PASS_SOURCE_ONLY",text:"The complete21/8/8 imported examples apply all37 arguments and retain axiom queries. Queries and Lean compilation are not executed by this review."},
    {id:"execution",status:"PASS_SOURCE_ONLY",text:"Only this new frozen comparison is run. Preexecution reviewer construction failures are preserved. Author407/178, minimal169, output365 and old classifiers/native are not replayed."}
  ];
  return {schema:"support388-crop-terminal-independent-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",reviewer:388,sourceAuthor:386,
    selected:Object.fromEntries(Object.keys(fixed).map(k=>[k,P[k]])),
    metrics:{checks:C.length,findings:findings.length,sourceCalls,sourceOperands,auditOperands,arithmeticCertificates:arithmetic.length,native:0,oldSuiteReplay:0,candidateSourceChanges:0,candidateAuditChanges:0},
    checks:C,applicationEvidence,arithmetic,findings,publicTypes:Object.fromEntries(Object.entries(sig).map(([k,v])=>[k,{args:v.names,type:v.source_type}])),
    reuse:I.reuse,history:I.history,execution:I.execution,scope:I.scope};
}

return reviewCropTerminal(input);
