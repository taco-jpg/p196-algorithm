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






function gs(sig){return sig.groups.map(g=>{const z=g.slice(1,-1),i=z.indexOf(":");return{names:z.slice(0,i).trim().split(/\s+/),type:z.slice(i+1).trim()};});}
function terms(s,n=Infinity){const out=[];let i=0;while(i<s.length&&out.length<n){while(/\s/.test(s[i]||"")&&i<s.length)i++;if(i>=s.length)break;const start=i;if("([{⟨".includes(s[i])){const st=[s[i++]];const close={")":"(","]":"[","}":"{","⟩":"⟨"};while(st.length&&i<s.length){const c=s[i++];if("([{⟨".includes(c))st.push(c);else if(")]}⟩".includes(c)&&st.pop()!==close[c])throw Error("term delimiter");}}else while(i<s.length&&!/\s/.test(s[i]))i++;out.push(s.slice(start,i));}return out;}
function strip(s){s=s.trim();while(s[0]==="("&&s.at(-1)===")"){let d=0,whole=true;for(let i=0;i<s.length-1;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(d===0){whole=false;break;}}if(!whole)break;s=s.slice(1,-1).trim();}return s;}
function tree(s){s=strip(s);for(const[op,key]of[["→","implies"],["∨","or"],["∧","and"]]){let d=0;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;else if(s[i]===")")d--;else if(d===0&&s[i]===op)return{op:key,l:tree(s.slice(0,i)),r:tree(s.slice(i+1)),raw:s};}}return{raw:s};}
function flatten(t,op="and"){const a=[];while(t.op===op){a.push(t.l.raw);t=t.r;}a.push(t.raw);return a;}
function tokens(s){const out=[],re=/\s*(→|∧|∨|≤|≥|≠|=|<|>|\+|-|\*|%|\(|\)|[A-Za-z_][A-Za-z0-9_'.]*|[0-9]+)/y;let i=0;while(i<s.length){if(!s.slice(i).trim())break;re.lastIndex=i;const m=re.exec(s);if(!m)throw Error("token "+s.slice(i));out.push(m[1]);i=re.lastIndex;}return out;}
const bp={"→":0,"∨":1,"∧":2,"=":3,"≤":3,"≥":3,"≠":3,"<":3,">":3,"+":4,"-":4,"*":5,"%":5};
function ast(s){const a=tokens(s);let i=0;const atom=t=>t==="("||/^(?:[A-Za-z_]|[0-9])/.test(t||"");function go(min=0){let x;if(a[i]==="("){i++;x=go();if(a[i++]!==")")throw Error("close "+s);}else{const t=a[i++];if(t===undefined)throw Error("empty "+s);x=/^[0-9]+$/.test(t)?{n:Number(t)}:{v:t};}while(i<a.length){if(atom(a[i])&&6>=min){const r=go(7);x={op:"app",l:x,r};continue;}const p=bp[a[i]];if(p===undefined||p<min)break;const op=a[i++],r=go(p+(["→","∧","∨"].includes(op)?0:1));x={op,l:x,r};}return x;}const r=go();if(i!==a.length)throw Error("trailing "+s);return r;}

function norm(a,sub={},fuel=30){
 if(fuel<0)throw Error("substitution cycle");
 let x;
 if(a.n!==undefined||a.v!==undefined)x=a;
 else{
  const l=norm(a.l,sub,fuel),r=norm(a.r,sub,fuel);
  if(a.op==="+"){
   const parts=[],take=t=>{if(t.op==="+"){take(t.l);take(t.r);}else parts.push(t);};take(l);take(r);
   const n=parts.filter(t=>t.n!==undefined).reduce((z,t)=>z+t.n,0),rest=parts.filter(t=>t.n===undefined).sort((a,b)=>JSON.stringify(a).localeCompare(JSON.stringify(b)));
   if(n||!rest.length)rest.push({n});
   x=rest.reduce((a,b)=>a?{op:"+",l:a,r:b}:b,null);
  }else if(a.op==="*"&&l.n!==undefined&&r.n!==undefined)x={n:l.n*r.n};
  else if(a.op==="*"&&(l.n===0||r.n===0))x={n:0};
  else if(a.op==="*"&&l.n===1)x=r;
  else if(a.op==="*"&&r.n===1)x=l;
  else if(a.op==="-"&&l.n!==undefined&&r.n!==undefined)x={n:Math.max(0,l.n-r.n)};
  else if(a.op==="-"&&r.n===0)x=l;
  else if(a.op==="-"&&r.n!==undefined&&l.op==="+"&&l.r.n!==undefined&&l.r.n>=r.n)x=norm({op:"+",l:l.l,r:{n:l.r.n-r.n}},sub,fuel);
  else x={op:a.op,l,r};
 }
 const replacement=sub[JSON.stringify(x)];
 return replacement?norm(replacement,sub,fuel-1):x;
}
function canon(s,eqs=[]){const sub={};for(const e of eqs){const a=ast(e);if(a.op!=="=")throw Error("rewrite not equality "+e);sub[JSON.stringify(norm(a.l))]=a.r;}return JSON.stringify(norm(ast(s),sub));}
function value(a,v){if(a.n!==undefined)return a.n;if(a.v!==undefined){if(!(a.v in v))throw Error("unknown scalar "+a.v);return v[a.v];}const l=value(a.l,v),r=value(a.r,v);switch(a.op){case"+":return l+r;case"*":return l*r;case"-":return Math.max(0,l-r);case"=":return l===r;case"≤":return l<=r;case"≥":return l>=r;case"<":return l<r;case">":return l>r;case"≠":return l!==r;case"∧":return l&&r;case"∨":return l||r;case"→":return!l||r;default:throw Error("scalar op "+a.op);}}
function affine(a){if(a.n!==undefined)return{$:a.n};if(a.v!==undefined)return{[a.v]:1};if(a.op==="+")return plus(affine(a.l),affine(a.r));if(a.op==="*"&&a.l.n!==undefined)return scale(affine(a.r),a.l.n);if(a.op==="*"&&a.r.n!==undefined)return scale(affine(a.l),a.r.n);throw Error("not affine");}
function clean(a){return Object.fromEntries(Object.entries(a).filter(([,v])=>v!==0).sort(([a],[b])=>a.localeCompare(b)));}
function plus(a,b){const c={...a};for(const[k,v]of Object.entries(b))c[k]=(c[k]||0)+v;return clean(c);}
function scale(a,n){return clean(Object.fromEntries(Object.entries(a).map(([k,v])=>[k,v*n])));}
function form(a){if(a.op==="≤")return plus(affine(a.r),scale(affine(a.l),-1));if(a.op==="=")return plus(affine(a.l),scale(affine(a.r),-1));throw Error("bound premise");}
function bareDecl(source,name){let s=U.decl(source,name).trim();while(s.endsWith("-/")){const p=s.lastIndexOf("/--");if(p<0)break;s=s.slice(0,p).trim();}return s;}


const I=input, checks=[], findings=[];
function check(label,condition,detail){const row={label,pass:!!condition};if(detail!==undefined)row.detail=detail;checks.push(row);if(!condition)throw Error("FAILED "+label+" "+JSON.stringify(detail));}
function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
function pin(raw,sha,label){const p=H.textPin(raw);check(label,p.git_blob===sha,p);return p;}
const pins={
 originalSource:pin(I.original.source,I.sourcePins.originalSource,"original source identity"),
 originalAudit:pin(I.original.audit,I.sourcePins.originalAudit,"original audit identity"),
 candidateSource:pin(I.candidate.source,I.sourcePins.candidateSource,"candidate source identity"),
 candidateAudit:pin(I.candidate.audit,I.sourcePins.candidateAudit,"candidate audit identity"),
 double:pin(I.double,I.sourcePins.double,"exact historical Double definition source"),
 d12:pin(I.d12,I.sourcePins.d12,"exact D12 guard-proof source")
};
check("metadata candidate pins",same(I.metadata.identities.source,pins.candidateSource)&&same(I.metadata.identities.audit,pins.candidateAudit));
const helper="matched_eight_expanded_guard_one_excludes_seven_eight_seventeen";
const oldHelper="guard_one_excludes_seven_eight_seventeen",guard="_root_.Direct196Nongrowth.DoubleLowGuard";
const publicNames=["growing_three_and_zero_back_next_impossible","eighteen_seventeen_guard_current_ports","matched_eight_future_impossible"],arities=[20,21,47];
const ns="P196.Direct196Nongrowth.MatchedEightFutureObstruction";
const guardDefinition=bareDecl(I.double,"DoubleLowGuard"),guardSig=U.signature(I.double,"DoubleLowGuard","def");
check("guard formal parameters",same(guardSig.names,["a","s","t"]));
check("guard result Prop",guardSig.returnType==="Prop");
const rhs=guardDefinition.slice(guardDefinition.indexOf(":=")+2).trim(),rhsAst=ast(rhs);
function substOnce(a,sub){if(a.v!==undefined&&Object.prototype.hasOwnProperty.call(sub,a.v))return sub[a.v];if(a.n!==undefined||a.v!==undefined)return a;return{op:a.op,l:substOnce(a.l,sub),r:substOnce(a.r,sub)};}
function parsedGuardCall(s){check("guard call exact prefix",s.startsWith(guard),s);const tail=s.slice(guard.length).trim(),args=terms(tail,3);check("guard has exactly three complete arguments",args.length===3&&terms(tail).length===3,args);return args;}
const expansions=[];
function verifyExpansion(before,after,label){
 const args=parsedGuardCall(before),expected=substOnce(rhsAst,{a:ast(args[0]),s:ast(args[1]),t:ast(args[2])}),actual=ast(after);
 check(label+" exact definition AST",same(actual,expected),{arguments:args});
 expansions.push({label,arguments:args,original:before,expanded:after,expected_ast:expected,actual_ast:actual});
}
function applyForward(original,edits,label){
 let s=original;
 for(let k=0;k<edits.length;k++){
  const e=edits[k],prefix=label+" edit"+(k+1);
  check(prefix+" whole before",same(H.textPin(s),e.whole_before));
  check(prefix+" before span",s.slice(e.at_utf16,e.at_utf16+e.before.length)===e.before);
  check(prefix+" before text pin",same(H.textPin(e.before),e.before_text_pin));
  check(prefix+" after text pin",same(H.textPin(e.after),e.after_text_pin));
  s=s.slice(0,e.at_utf16)+e.after+s.slice(e.at_utf16+e.before.length);
  check(prefix+" whole after",same(H.textPin(s),e.whole_after));
 }
 return s;
}
function applyReverse(candidate,edits,label){
 let s=candidate;
 for(let k=edits.length-1;k>=0;k--){
  const e=edits[k],prefix=label+" inverse"+(k+1);
  check(prefix+" whole after",same(H.textPin(s),e.whole_after));
  check(prefix+" after span",s.slice(e.at_utf16,e.at_utf16+e.after.length)===e.after);
  s=s.slice(0,e.at_utf16)+e.before+s.slice(e.at_utf16+e.after.length);
  check(prefix+" whole before",same(H.textPin(s),e.whole_before));
 }
 return s;
}
check("source exactly six edits",I.edits.source_edits.length===6);
check("audit exactly two edits",I.edits.audit_edits.length===2);
const se=I.edits.source_edits,ae=I.edits.audit_edits;
check("only D12 import removed",se[0].before==="import P196.Direct196Nongrowth.SevenFourTwelveObstruction\n"&&se[0].after==="");
for(let k=1;k<=3;k++)verifyExpansion(se[k].before,se[k].after,"source guard"+k);
for(let k=0;k<2;k++)verifyExpansion(ae[k].before,ae[k].after,"audit guard"+(k+1));
check("sole qualified helper rename",se[4].before==="P196.Direct196Nongrowth.SevenFourTwelveObstruction."+oldHelper&&se[4].after===helper);
const oldDecl=bareDecl(I.d12,oldHelper),newDecl=bareDecl(I.candidate.source,helper);
check("insert exactly private helper and two newlines",se[5].before===""&&se[5].after===newDecl+"\n\n");
check("helper old-copy exact",I.edits.helper_copy.original_declaration===oldDecl);
check("helper new-copy exact",I.edits.helper_copy.candidate_declaration===newDecl);
check("helper exactly five changes",I.edits.helper_copy.edits.length===5);
const he=I.edits.helper_copy.edits;
check("helper private/name-only change",he[0].before==="theorem "+oldHelper&&he[0].after==="private theorem "+helper);
verifyExpansion(he[1].before,he[1].after,"private helper guard");
const unfold="    unfold "+guard+" at hGuard\n";
for(let k=2;k<5;k++)check("helper only redundant unfold deletion "+k,he[k].before===unfold&&he[k].after==="");
check("helper exact forward transport",applyForward(oldDecl,he,"helper")===newDecl);
check("helper exact reverse transport",applyReverse(newDecl,he,"helper")===oldDecl);
check("source exact whole forward transport",applyForward(I.original.source,se,"source")===I.candidate.source);
check("audit exact whole forward transport",applyForward(I.original.audit,ae,"audit")===I.candidate.audit);
check("source exact whole reverse transport",applyReverse(I.candidate.source,se,"source")===I.original.source);
check("audit exact whole reverse transport",applyReverse(I.candidate.audit,ae,"audit")===I.original.audit);
check("provided inverse complete source exact",I.inverse.source.complete_recovered_original===I.original.source&&I.inverse.source.exact===true);
check("provided inverse complete audit exact",I.inverse.audit.complete_recovered_original===I.original.audit&&I.inverse.audit.exact===true);
check("provided inverse complete helper exact",I.inverse.helper.complete_recovered_original===oldDecl&&I.inverse.helper.exact===true);
const decls=s=>Array.from(s.matchAll(/^(private )?(?:theorem|def) ([A-Za-z_][A-Za-z0-9_']*)/gm),m=>({private:!!m[1],name:m[2]}));
const od=decls(I.original.source),nd=decls(I.candidate.source);
check("public declaration list unchanged",same(od.filter(x=>!x.private),nd.filter(x=>!x.private)));
check("exact three public declarations",same(nd.filter(x=>!x.private).map(x=>x.name),publicNames));
check("only one private declaration added",nd.length===od.length+1&&nd.filter(x=>x.private).some(x=>x.name===helper));
const oldPrivates=od.filter(x=>x.private);
check("thirteen old private declarations",oldPrivates.length===13);
for(const d of oldPrivates)check("unchanged private "+d.name,bareDecl(I.original.source,d.name)===bareDecl(I.candidate.source,d.name));
check("no original guard definition shadow",!/\b(?:def|theorem|axiom|opaque|abbrev)\s+DoubleLowGuard\b/.test(I.candidate.source+"\n"+I.candidate.audit));
check("no D12 or Double or Scalar source reference",!/(SevenFourTwelveObstruction|DoubleLowGuard|\.Scalar\b|\.Double\b)/.test(I.candidate.source));
check("no Double guard audit reference",!I.candidate.audit.includes("DoubleLowGuard"));
const imports=s=>Array.from(s.matchAll(/^import (.+)$/gm),m=>m[1]);
check("only accepted two direct imports",same(imports(I.candidate.source),["P196.Direct196Nongrowth.SevenThreeForwardObstruction","P196.Direct196Nongrowth.MatchedEightCurrentPorts"]));
check("audit only selected module import",same(imports(I.candidate.audit),[ns]));
const fullTypes=[];
for(let i=0;i<publicNames.length;i++){
 const name=publicNames[i],os=U.signature(I.original.source,name),nsig=U.signature(I.candidate.source,name),as=U.signature(I.candidate.audit,"audit_"+name);
 check(name+" exact arity",os.names.length===arities[i]&&nsig.names.length===arities[i]&&as.names.length===arities[i]);
 check(name+" original caller order",same(os.names,nsig.names));
 check(name+" audit caller order",same(nsig.names,as.names));
 const og=gs(os),ng=gs(nsig),ag=gs(as);
 check(name+" binder group counts retained",og.length===ng.length&&ng.length===ag.length);
 for(let j=0;j<og.length;j++){
  check(name+" group"+j+" names",same(og[j].names,ng[j].names)&&same(ng[j].names,ag[j].names));
  if(og[j].type.startsWith(guard))verifyExpansion(og[j].type,ng[j].type,name+" group"+j+" type");
  else check(name+" group"+j+" unchanged type",og[j].type===ng[j].type);
  check(name+" group"+j+" applied audit type",ng[j].type===ag[j].type);
 }
 check(name+" conclusion unchanged",os.returnType===nsig.returnType&&nsig.returnType===as.returnType);
 const meta=I.metadata.public_endpoints[i];
 check(name+" metadata whole old/new types",meta.original_complete_type===os.source_type&&meta.candidate_complete_type===nsig.source_type&&same(meta.argument_names,nsig.names)&&meta.arity===arities[i]);
 const auditDecl=bareDecl(I.candidate.audit,"audit_"+name),auditBody=auditDecl.slice(auditDecl.indexOf(":= by")+5).trim();
 check(name+" full fully qualified applied audit",auditBody==="exact "+ns+"."+name+" "+nsig.names.join(" "),auditBody);
 fullTypes.push({name:ns+"."+name,arity:arities[i],argument_names:nsig.names,original_type:os.source_type,candidate_type:nsig.source_type,return_type:nsig.returnType});
}
const qs=s=>s.split("\n").filter(l=>/^#print axioms /.test(l));
check("source query lines unchanged",same(qs(I.candidate.source),qs(I.original.source)));
check("audit three fully qualified axiom queries",same(qs(I.candidate.audit),publicNames.map(x=>"#print axioms "+ns+"."+x)));
for(const [kind,s] of Object.entries(I.candidate)){
 const noComments=s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 check(kind+" no proof holes or unsafe declarations",!/\b(sorry|admit|axiom|opaque|unsafe|implemented_by)\b/.test(noComments));
 check(kind+" autoImplicit disabled",s.includes("set_option autoImplicit false"));
}
check("unchanged public20 whole proof",bareDecl(I.original.source,publicNames[0])===bareDecl(I.candidate.source,publicNames[0]));
const ohs=U.signature(I.d12,oldHelper),nhs=U.signature(I.candidate.source,helper);
check("private helper same four callers",same(ohs.names,["a","h","t","hGuard"])&&same(ohs.names,nhs.names));
check("private helper same conclusion",ohs.returnType===nhs.returnType);
check("private helper has one call",U.count(I.candidate.source,helper)===2);
const callAt=I.candidate.source.indexOf(helper,I.candidate.source.indexOf(helper)+helper.length),callArgs=terms(I.candidate.source.slice(callAt+helper.length),4);
check("same four helper arguments",same(callArgs,["(s i)","(backCarry s (L+1) (i+1))","z","hGuard'"]),callArgs);
check("local guard supplied solely by original hSLow rewrite",I.candidate.source.includes(":= by\n    simpa only [hSLow] using hGuard\n  have hExcluded :="));
pin(I.oldPeerRaw.reproduction,"5240f3a3d8fc6bd3e04d3b1e798c04580ebf8189","exact original peer reproduction");
pin(I.oldPeerRaw.report,"83e684bafda6143c0661a160c61634d111f018e4","exact original peer report");
check("old report parsed exact",same(JSON.parse(I.oldPeerRaw.report),I.originalPeer.report));
check("old report source and audit bind original",same(I.originalPeer.report.source,pins.originalSource)&&same(I.originalPeer.report.audit,pins.originalAudit));
check("old289 review retained without rerun",I.originalPeer.report.checks===289&&I.originalPeer.report.findings===20&&I.originalPeer.report.status==="PASS_SOURCE_ONLY_UNCOMPILED");
const acceptance=[
 {key:"root54",receipt:"ec356458bcb87e9479e9aebe853d6eb3f1458c67",source:"a33e0885ad2f20c63360039cbe437ea8dc246bcf",obj:"d345b2e9e45a847cd127049162879e620fa1920a",arity:[10,23,21]},
 {key:"current32",receipt:"b50ef4dc2187008b1eb5c800a6ce2ab13d9de6e0",source:"292f578b3b64a7a825f45ca85ba78b4a588f4b6e",obj:"9ddabb57926862a8df0b65ad83ed1c86ea50147e",arity:[32]}
];
for(const a of acceptance){
 pin(I.acceptedRaw[a.key],a.receipt,a.key+" exact scoped admission");
 check(a.key+" parsed admission exact",same(JSON.parse(I.acceptedRaw[a.key]),I.accepted[a.key]));
 pin(I.acceptedSources[a.key],a.source,a.key+" accepted source exact");
 const r=I.accepted[a.key];
 check(a.key+" accepted status",r.status.startsWith("ADMITTED_EXACT_CONDITIONAL"));
 check(a.key+" exact public arities",same(r.full_public_arities,a.arity));
 check(a.key+" three successful native stages",r.native_stages.length===3&&r.native_stages.every(x=>x.status==="PASS"&&x.exit_code===0));
 check(a.key+" source and object compile binding",r.native_stages[0].input_identity.git_blob===a.source&&r.native_stages[0].output_products.some(x=>x.git_blob===a.obj));
 check(a.key+" exact admitted object",r.source_pair.some(x=>x.identity.git_blob===a.obj));
 check(a.key+" standard axiom allowlist",same([...r.allowed_axioms].sort(),["Classical.choice","Quot.sound","propext"].sort()));
 check(a.key+" existing native counts retained",r.native_calls===3&&r.whole_branch_closures===0);
}
pin(I.acceptedRaw.foundation,"13e2d761d4eebec5942198e0fe67983e635ff06e","accepted Foundation copy authority");
check("Foundation source/object binding",I.accepted.foundation.source.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2"&&I.accepted.foundation.object.git_blob==="63f80c5d3211e3835241337b7622593246519fb3");
check("candidate not native selected",I.metadata.execution.source_selection===false&&I.metadata.execution.native===0&&I.metadata.execution.activation===0);
check("old queue reconciliation retained",I.scope.queueReconciliationOwner===365&&I.metadata.execution.queue_reconciliation_owner===365);
check("no old theorem or arithmetic replay",I.scope.oldArithmeticReexecutions===0&&I.scope.oldPeerReexecutions===0&&I.scope.newArithmetic===0&&I.scope.native===0&&I.scope.host===0);
findings.push(
"All six source edits, both audit edits, and five helper edits have exact forward/reverse whole-byte evidence; every unchanged byte is retained.",
"The exact a/s/t DoubleLowGuard definition is independently parsed and simultaneously substituted at all six edited applications. No shadow definition or weakened premise is introduced.",
"All public20/21/47 parameters, premise groups, conclusions and caller ordering are retained after exact definition expansion.",
"The old D12 guard proof is private and byte-identical after name/private, exact guard expansion, and three now-redundant unfold deletions. No new arithmetic proof is asserted.",
"All thirteen original private declarations are literal. Public20 is literal. Public21/47 retain their other proof bytes under whole-file transport.",
"Full imported audits apply all88 arguments and retain their three fully qualified axiom queries.",
"Both direct imports are admitted Root54 and Current32 modules; their exact compiled source/object and standard axiom bindings are included.",
"The accepted Foundation copy authority is retained. D12, Double and Scalar no longer occur in the candidate dependency surface.",
"The historical289/20 source/arithmetic review is source-pinned and reused without execution. It is not represented as native evidence.",
"The repaired source remains unselected until native365 reconciles the old queue/charges and chooses the exact source pair.",
"No new public mathematical statement or global P196 closure is claimed. Actual Lean compile, replay and imported audit remain pending."
);
return {schema:"p196-root370-future88-dependency-transport-independent-report-v1",status:"PASS_SOURCE_ONLY_EXACT_DEPENDENCY_TRANSPORT",checks:checks.length,findings:findings.length,source:pins.candidateSource,audit:pins.candidateAudit,original_source:pins.originalSource,original_audit:pins.originalAudit,check_results:checks,findings_detail:findings,definition:{source:pins.double,exact_declaration:guardDefinition,rhs,ast:rhsAst},expansions,full_public_types:fullTypes,public_arities:arities,public_arguments:88,private_helper:{name:helper,old_source:pins.d12,old_declaration:oldDecl,new_declaration:newDecl,caller_arguments:callArgs},source_queries:qs(I.candidate.source),audit_queries:qs(I.candidate.audit),reused:{original_peer:"5240f3a3d8fc6bd3e04d3b1e798c04580ebf8189",original_report:"83e684bafda6143c0661a160c61634d111f018e4",root54:"ec356458bcb87e9479e9aebe853d6eb3f1458c67",current32:"b50ef4dc2187008b1eb5c800a6ce2ab13d9de6e0",foundation:"13e2d761d4eebec5942198e0fe67983e635ff06e"},scope:I.scope,selected:false,actual_native:null,whole_P196:"UNDECIDED"};
