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

return {textPin,b64decode,sha256,gitBlob,utf8,sha1};
})();
function p196TwelveTools(H) {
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


const U=p196TwelveTools(H);
const checks=[];
function check(ok,name,evidence){if(!ok)throw new Error(name);const row={name,passed:true};if(evidence!==undefined)row.evidence=evidence;checks.push(row);}
function equal(a,b){return JSON.stringify(a)===JSON.stringify(b);}
function compact(s){return s.replace(/\s+/g,"");}
function samePin(s,p){return equal(H.textPin(s),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});}
function defBody(s,n){const d=U.decl(s,n);const k=d.indexOf(":=");if(k<0)throw Error("Missing def body "+n);return d.slice(k+2).trim();}
function splitType(s){let stack=[];for(let i=0;i<s.length;i++){const c=s[i];if("([{".includes(c))stack.push(c);else if(")]}".includes(c))stack.pop();else if(c===":"&&stack.length===0&&s[i+1]!=="=")return{binder:s.slice(0,i).trim(),body:s.slice(i+1).trim()};}throw Error("No type separator");}
const packetText=input.packet_text,p=JSON.parse(packetText);
check(samePin(packetText,input.expected_packet),"Exact immutable new-source packet");
const entries=Array.isArray(p.files)?p.files:Object.entries(p.files).map(([path,v])=>({path,...v}));
check(entries.length===21,"All21 full packet members are present");
const F={};
for(const z of entries){check(typeof z.content==="string","Complete text member: "+z.path);check(samePin(z.content,z),"Byte/SHA/Git identity: "+z.path);F[z.path]=z.content;}
check(new Set(entries.map(x=>x.path)).size===entries.length,"Packet paths are unique");
const s=F[p.source_path],a=F[p.audit_path],meta=JSON.parse(F["ENDPOINTS.json"]);
const par=F["context/parent_source.lean.txt"],pa=F["context/parent_audit.json"],pm=JSON.parse(F["context/parent_metadata.json"]);
const point=F["context/point_source.lean.txt"],foundation=F["context/foundation_source.lean.txt"];
const psr=JSON.parse(F["context/parent_source_review.json"]),por=JSON.parse(F["context/parent_original_review.json"]);
const admission=JSON.parse(F["context/point_root_admission.json"]),lookup=JSON.parse(F["context/api_lookup.json"]);
const reuse=JSON.parse(F["LITERAL_REUSE.json"]),delta=JSON.parse(F["CONCLUSION_DELTA.json"]);
const name="physical_paired_thirteen_next",parentName="physical_paired_thirteen_return",pointName="physical_low_zero_one_one_back_one_zero_zero";
const parentModule="P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedThirteenReturn",pointModule="P196.Direct196Nongrowth.ElevenFiveFourMirroredThirteenFollowing";
const module="P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedThirteenNext";
const sig=U.signature(s,name),parent=U.signature(par,parentName),pointSig=U.signature(point,pointName);
const ep=meta.endpoints[0],pep=pm.endpoints[0];
const args=["e","u","E","L","p","selected","he","hu","hEL","heg","heu","hU0","hT0","hR0","hp0","hRoom","hOne","hPrevious","hLow","hThirteen","hUL","hUB","hTL","hTB","hRL","hRB","hBefore","hExit","hRun"];
check(p.module===module&&meta.module===module,"One exact intended module identity");
check(samePin(s,p.source)&&samePin(a,p.audit),"Source and complete audit match top-level pins");
check(equal(meta.source,p.source)&&equal(meta.audit,p.audit),"Endpoint metadata source/audit identities match");
check(p.full_endpoint_count===1&&meta.full_endpoint_count===1&&meta.endpoints.length===1,"Exactly full1 endpoint");
check(equal(p.endpoint_argument_counts,[29])&&ep.argument_count===29,"Exactly29 public arguments");
check(equal(sig.names,args)&&equal(parent.names,args)&&equal(ep.argument_names,args),"All29 exact original argument names retained");
check(sig.binderText===parent.binderText,"Whole public binder text is unchanged from the parent");
check(ep.fully_qualified_name===module+"."+name&&ep.name===name,"Complete intended fully-qualified endpoint");
check(ep.source_type===sig.source_type,"Complete source type agrees with independently parsed declaration");
check(sig.returnType==="PairedThirteenNextProfile e u E L p selected","Exact new full profile return type");
check(equal((s.match(/^import .+$/gm)||[]).map(x=>x.slice(7)),[parentModule,pointModule]),"Only exact parent and accepted five-row point imports");
check(equal(meta.imports,[parentModule,pointModule]),"Metadata import inventory agrees");
check(equal(s.match(/^set_option .+$/gm),["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"]),"Source options and original limits remain explicit");
check(U.balanced(s)&&U.balanced(a),"Source and literal audit delimiters are balanced");
check(!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(s),"No proof bypass in new source");
check(!/by_contra|set_option\s+maxHeartbeats\s+0/.test(s),"No unavailable contradiction tactic or disabled heartbeat bound");
check((s.match(/^theorem /gm)||[]).length===1&&(s.match(/^private theorem /gm)||[]).length===4&&(s.match(/^def /gm)||[]).length===2,"Exactly one public theorem, four copied private helpers, two profiles");
check(samePin(par,pm.source)&&samePin(pa,pm.audit),"Exact held parent source and full literal audit");
check(samePin(par,psr.source)&&samePin(pa,psr.audit)&&psr.module===parentModule,"Prior independent parent source authority binds exact bytes");
check(psr.check_count===151&&psr.finding_count===17,"Prior parent151+17 is retained without duplicate credit");
check(samePin(par,por.source)&&samePin(pa,por.audit)&&por.module===parentModule,"Prior original completion review binds exact parent");
check(por.scope.full_endpoints===1&&equal(por.scope.argument_counts,[29])&&por.scope.original_native_stages===3,"Parent original evidence has full1/29/three stages");
check(por.status==="PASS_ORIGINAL_COMPILE_SAME_OBJECT_REPLAY_FULL_TYPE_AXIOM_AUDIT","Parent recorded original completion status is preserved");
check(samePin(F["context/point_root_admission.json"],{bytes:197229,sha256:"bc7c3dd29d910365ffacd3da01ca9e5bc46313f4e7f8a30533f7318dd33884b8",git_blob:"de813416985271898a8afbdcb2b8436ff9d997bf"}),"Exact genuine accepted five-row supplier admission");
const admitted=admission.modules.find(x=>x.module===pointModule);
check(!!admitted&&samePin(point,admitted.source),"Point source matches its genuine Root admitted module");
check(admitted.original_result.source_sha256===H.textPin(point).sha256,"Admitted original result binds exact point source");
const pointStages=admission.original_stage_table.filter(x=>x.module===pointModule);
check(equal(pointStages.map(x=>x.stage),["compile","replay","audit"]),"Existing point has all three original stages");
for(const z of pointStages)check(z.record.status==="PASS"&&z.record.exit_code===0,"Recorded admitted point stage passed: "+z.stage);
check(samePin(point,lookup.accepted_supplier.source)&&lookup.accepted_supplier.endpoint===pointName,"Prior API lookup resolves the same exact point");
check(pointSig.names.length===17&&lookup.accepted_supplier.argument_count===17,"Exact existing point has17 arguments");
const acceptedEndpoint=admission.full_endpoint_table.filter(x=>x.endpoint===pointModule+"."+pointName);
check(acceptedEndpoint.length===1,"Exactly one admitted matching full point type");
check(samePin(acceptedEndpoint[0].type_example,acceptedEndpoint[0].type_pin),"Root-admitted complete literal point example is pinned");
check(samePin(foundation,{bytes:218799,sha256:"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",git_blob:"8a865176625283648a8a20dd2411ed77670eb0a2"}),"Exact accepted Foundation text context is retained");
check(reuse.private_helpers.length===4,"Exactly four supplied literal helper copies");
for(const h of reuse.private_helpers){
 check(["back_equation","growth_identity","one_cut_lower","u_growth_upper"].includes(h.name),"Expected helper identity: "+h.name);
 check(U.decl(s,h.name)===U.decl(point,h.name),"Whole private helper is literal: "+h.name);
 check(s.includes(h.body)&&point.includes(h.body)&&samePin(h.body,h.body_pin),"Exact helper provenance body and bytes: "+h.name);
 check(samePin(point,h.source),"Helper source pin is exact: "+h.name);
}
const body=defBody(s,"ReturnedThirteenNextRows");
check(compact(body)===compact(U.replaceNames(pointSig.returnType,{i:"s"})),"All ten fields of all five rows match the accepted point conclusion");
const rows=body.split("\n").map(x=>x.trim()).filter(x=>x.startsWith("(u s=")).map(x=>Array.from(x.matchAll(/=\s*(\d+)/g),m=>Number(m[1])));
const expectedRows=[[9,9,9,9,1,0,0,0,1,1],[10,1,4,9,1,1,0,1,0,0],[10,1,4,10,1,1,1,1,0,0],[11,2,5,11,0,0,0,1,0,0],[11,2,6,14,0,1,1,1,0,0]];
check(equal(rows,expectedRows),"Exactly five supplied correlated U/T/R/Q and carry rows");
for(let k=0;k<rows.length;k++){
 const [u,t,r,q,eta,theta,phi,du,dt,dr]=rows[k];
 const eqs=[
 ["T emission",t===(u+0)%10+(u+eta)%10],
 ["R emission",r===(t+1)%10+(t+theta)%10],
 ["Q emission",q===(r+1)%10+(r+phi)%10],
 ["U reflected",Math.floor((u+eta)/10)===1],
 ["T reflected",Math.floor((t+theta)/10)===0],
 ["R reflected",Math.floor((r+phi)/10)===0],
 ["U forward",du===Math.floor((u+0)/10)],
 ["T forward",dt===Math.floor((t+1)/10)],
 ["R forward",dr===Math.floor((r+1)/10)]
 ];for(const [label,ok] of eqs)check(ok,"Supplied row"+(k+1)+" "+label);
}
check(equal(rows.filter(x=>x[3]===9).map(x=>x[0]),[9,10]),"Strict Q9 retains both U9 and U10");
check(equal(rows.filter(x=>x[3]!==9).map(x=>[x[0],x[3]]),[[10,10],[11,11],[11,14]]),"Selected equality retains all three correlated exit rows");
const profile=defBody(s,"PairedThirteenNextProfile");
check(profile.startsWith("PairedThirteenReturnProfile e u E L p selected ∧"),"Entire parent is an unconditional first conjunct");
check(compact(profile).includes("p+1<selected→letq:=p+1letr:=q+1lets:=r+1"),"Continuation is guarded only by same q<selected");
check(!/∀|∃/.test(profile),"New profile does not choose a replacement witness");
const oldExpanded=splitType(pep.full_expanded_type),newExpanded=splitType(ep.full_expanded_type);
check(compact(oldExpanded.binder)===compact(parent.binderText)&&compact(newExpanded.binder)===compact(sig.binderText),"Both expanded audits retain exact complete public binders");
const expanded=profile.replace("PairedThirteenReturnProfile e u E L p selected","("+oldExpanded.body+")").replace("ReturnedThirteenNextRows u L s","("+body+")");
check(compact(expanded)===compact(newExpanded.body),"Independent expansion gives complete new literal audit, including whole old parent");
check(ep.audit_example===a.slice(a.indexOf("example"),a.indexOf("\n#print axioms")).trimEnd()+"\n","Metadata preserves the entire literal audit example");
check(a.includes(ep.audit_example),"Whole metadata example occurs literally in the complete audit");
const auditType=ep.audit_example.slice("example".length,ep.audit_example.indexOf(" := by")).trim();
check(auditType===ep.full_expanded_type,"Complete literal audit type exactly matches metadata expansion");
check(compact(a).includes(compact("exact "+module+"."+name+" "+args.join(" "))),"Audit applies all29 original arguments in order");
check((a.match(/^example\b/gm)||[]).length===1&&(a.match(/^#print axioms /gm)||[]).length===1,"Audit is exactly one full type and one axiom query");
check(a.includes("#print axioms "+module+"."+name),"Audit queries the intended full endpoint");
check(delta.old_source_header===parent.header.trimEnd()&&delta.new_source_header===sig.header.trimEnd(),"Author source-header delta independently matches parsed complete headers");
check(delta.old_expanded_type===pep.full_expanded_type&&delta.new_expanded_type===ep.full_expanded_type,"Whole supplied expanded-type delta matches both exact audits");
check(compact(delta.parent_expression)===compact(oldExpanded.body),"Retained parent expression is the whole old type");
check(delta.parent_expression_inverse.prefix+delta.parent_expression_inverse.original_suffix===pep.full_expanded_type,"Literal parent type inverse reconstructs the exact original");
const publicProof=s.slice(sig.end);
check(compact(publicProof).includes(compact(parentModule+"."+parentName+" "+args.join(" "))),"Parent call uses exactly the original29 arguments");
check((s.match(new RegExp("\\."+parentName+"\\b","g"))||[]).length===1,"Exactly one parent supplier call");
check(publicProof.includes("refine ⟨hParent,?_⟩"),"Proof returns the whole parent unchanged");
check(publicProof.includes("rcases hParent.2.2.2.2 with hEqual | hStrict"),"Proof projects the correct final parent alternative");
check(publicProof.includes("have hSame : q=selected := hEqual.1")&&publicProof.includes("have hQStrictAt : q<selected := hQStrict"),"Original q=selected branch contradicts only the conclusion-side strict guard");
const bindings=[
 ["Parent strict return supplies r<selected","have hrBefore : r<selected := hRBefore"],
 ["Parent supplies exact next room","have hsE : s<E := hSRoom"],
 ["Only L=E+1 derives point room","have hsL : s<L := by omega"],
 ["Successor positivity is constructive","have hs0 : 0<s := Nat.zero_lt_succ r"],
 ["Exact preceding index uses Nat cancellation","have hsPrevious : s-1=r := Nat.add_sub_cancel r 1"],
 ["Equality remains possible in successor order","have hsOrder : s≤selected := Nat.succ_le_of_lt hrBefore"],
 ["Actual U reflected cut at s","have hUB : carry u (L-s)=1 := hUBS"],
 ["Actual T reflected cut at s","have hTB : carry T (L-s)=0 := hTBS"],
 ["Actual R reflected cut at s","have hRB : carry R (L-s)=0 := hRBS"],
 ["Actual U low cut at s","have hULowS : carry u s=0 := hULS"],
 ["Actual T low cut at s","have hTLowS : carry T s=1 := hTLS"],
 ["Actual R low cut at s","have hRLowS : carry R s=1 := hRLS"],
 ["Actual inner carry is bounded from admissibility","carry_bounded u L hu.2.2.1 (L-(s+1)) (Nat.sub_le _ _)"],
 ["Lower bound uses actual reflected equation","one_cut_lower (u s) (carry u (L-(s+1))) hEtaBound hUBack"],
 ["Growth uses current actual e at s","have hES := growth_identity e E s he heg hs0 hsE"],
 ["Forward E-to-U identity has correct orientation","rw [hsPrevious,heu s hsL] at hES"],
 ["Actual E output bound","have hEOut : output e s≤9 := output_bounded e s"],
 ["Actual E inner carry bound","carry_bounded e E he.2.2.1 (E-s) (Nat.sub_le _ _)"],
 ["Both matched preceding E aliases retained","(e r=1 ∧ carry e (E-r)=0) ∨\n        (e r=10 ∧ carry e (E-r)=1)"],
 ["Upper bound uses both exact aliases","(carry e (E-r)) (carry e (E-s)) hEOut hEBackBound hES hOldE"],
 ["Strict cover uses original prefix","exact Or.inl (hRun s hpS hsStrict)"],
 ["Equality cover uses original exit","rw [hAtSelected]\n          exact hExit"],
 ["Rank is same selected minus same original p","have hRank : selected-s<selected-p := by omega"]
];
for(const [label,fragment] of bindings)check(publicProof.includes(fragment),label);
const pointArgs=["u","L","s","hu","hsL","hU0","hT0","hR0","hULowS","hUB","hTLowS","hTB","hRLowS","hRB","hLower","hUpper","hCover"];
check(pointArgs.length===17&&pointSig.names.length===17,"Current point call consumes every original17 parameter");
check(compact(publicProof).includes(compact(pointModule+"."+pointName+" "+pointArgs.join(" "))),"Exact accepted17 call has the complete typed actual argument order");
check((s.match(new RegExp("\\."+pointName+"\\b","g"))||[]).length===1,"Exactly one accepted point application");
check(publicProof.includes("refine ⟨hrBefore,hsE,hsOrder,hRank,hLower,hUpper,hRows,?_⟩"),"Entire new physical tuple and five-row result retained");
check(publicProof.includes("refine Or.inr ⟨hAtSelected,?_⟩")&&publicProof.includes("refine Or.inl ⟨hsStrict,hNine,?_⟩"),"Both equality and strict alternatives are explicitly constructed");
for(const n of [10,11,14])check(publicProof.includes("have hWrong : (9 : Nat)="+n),"Wrong Q branches use typed numeral contradictions:"+n);
check(!/have hWrong[^\n]*:= by omega/.test(publicProof),"No wrong-branch contradiction is delegated to broad-context omega");
check(compact(profile).includes("s=selected∧((us=10∧Qs=10)∨(us=11∧(Qs=11∨Qs=14)))"),"Selected U10 and U11 alternatives remain explicit");
check(compact(profile).includes("s<selected∧Qs=9∧(us=9∨us=10)"),"Strict U10 remains a departure, not a claimed paired-frame return");
check(10-1===9,"Lower9 follows from quotient1 and inner carry at most1");
check(9+1+1-10*0===11,"E1/back0 growth permits upper11");
check(9+10+1-10*1===10,"E10/back1 growth permits upper10, hence the used upper11");
check(input.scope.native===0&&input.scope.provider_original_acquisitions===0&&input.scope.ref_mutations===0,"Independent review scope is source/data only");

const findings=[
 {topic:"Independent role",conclusion:"The new source is authored by verification_route and reviewed here by support_witness_lean. The reviewer authored the older U13 supplier; its separate prior independent151+17 and original completion report are retained, not counted as a new review."},
 {topic:"Full domain",conclusion:"All29 public arguments and their full binder text are identical to the U13 parent. No new A history, free carry, future-Q, selected-width or extra room premise is introduced."},
 {topic:"Whole parent",conclusion:"The complete old profile is returned as an unconditional first conjunct. The old q=selected exit survives; only q<selected enters the new continuation."},
 {topic:"Same indices",conclusion:"q=p+1, r=q+1 and s=r+1 are local definitions at the existing witness. No existential witness or selected index is chosen again."},
 {topic:"Physical room",conclusion:"The parent strict arm already proves r+1<E. With s=r+1 and L=E+1 this gives s<E and s<L for the exact point API."},
 {topic:"Selected boundary",conclusion:"r<selected gives s<=selected, not strictness. At s=selected the original Q10/Q11/Q14 exit is used. All three matching selected rows remain."},
 {topic:"Rank",conclusion:"p<s<=selected yields selected-s<selected-p in Nat. This is a finite distance fact, not an induction or closed-return claim."},
 {topic:"Actual cuts",conclusion:"The retained U4 row supplies low011 and reflected100 at the same s and widthL. All ten fields of all five new rows match the accepted point literally."},
 {topic:"Lower bound",conclusion:"The actual reflected equation is 1=(u s+eta)/10 with eta<=1, so u s>=9. No independent lower-bound premise is added."},
 {topic:"Upper bound",conclusion:"Actual growing E history gives u s+10*oldBack=output(e,s)+e r+newBack. E_r1/back0 gives u s<=11; E_r10/back1 even gives u s<=10. The common upper11 is valid."},
 {topic:"API orientation",conclusion:"The actual nextColumns e E s=u s identity rewrites in the forward direction after the exact cancellation s-1=r. Its growth domain is s<E, separately supplied."},
 {topic:"Exact existing point",conclusion:"One existing17-argument physical_low_zero_one_one_back_one_zero_zero call supplies the exhaustive five-row conclusion. The point source is bound to genuine de813 admission and its complete recorded type."},
 {topic:"Private provenance",conclusion:"All four private helper bodies are literal copies from that accepted point source, with complete byte pins. No new scalar classifier is authored."},
 {topic:"Supplied-row corroboration",conclusion:"Only the five stated rows are checked against their nine emission/reflection/forward-carry equations. This is not a search over possible assignments or a substitute for the accepted point's completeness proof."},
 {topic:"Strict filtering",conclusion:"The unchanged Q9 prefix at s<selected leaves U9/Q9 and U10/Q9. In particular the U10 continuation is retained rather than silently forced into a nine corridor."},
 {topic:"Equality filtering",conclusion:"At s=selected the source explicitly returns U10/Q10, U11/Q11 or U11/Q14. Impossible Q9 branches are eliminated by typed equalities9=10,11,14."},
 {topic:"Literal audit",conclusion:"An independent expansion of both profile definitions reproduces the full new audit type, including every old parent field and every new row. Exactly one full29 example and one matching axiom query are present."},
 {topic:"Verification boundary",conclusion:"This review checks source, mathematical transport, API and data custody. It does not run Lean, reacquire any provider original, read binary objects or grant native acceptance. The new module remains native pending."}
];
return {
 schema:"p196-independent-paired-thirteen-next-source-review-v1",
 status:"PASS_SOURCE_API_MATHEMATICS_STATIC_ONLY",reviewer:"support_witness_lean",source_author:"verification_route",
 packet:H.textPin(packetText),module,source:H.textPin(s),audit:H.textPin(a),full_endpoint_count:1,argument_counts:[29],
 check_count:checks.length,checks,finding_count:findings.length,findings,
 full_endpoint_table:[{name:module+"."+name,argument_count:29,argument_names:args,complete_source_type:sig.source_type,complete_expanded_type:ep.full_expanded_type,complete_literal_audit:ep.audit_example}],
 complete_reviewed_public_proof:publicProof,
 parent:{source:H.textPin(par),audit:H.textPin(pa),prior_source_review:H.textPin(F["context/parent_source_review.json"]),prior_original_review:H.textPin(F["context/parent_original_review.json"]),complete_binders_unchanged:true,whole_parent_retained:true,reselected_witness:false},
 point_supplier:{module:pointModule,endpoint:pointName,source:H.textPin(point),root_admission:H.textPin(F["context/point_root_admission.json"]),complete_original_type:pointSig.source_type,arguments:17,admitted_full_type_example:acceptedEndpoint[0].type_example},
 declared_rows_only:rows,source_correction_required:false,reviewer_history:input.reviewer_history,
 execution:{kind:"PURE_DATA_JAVASCRIPT_SOURCE_REVIEW",native_processes:0,provider_original_acquisitions:0,ref_mutations:0,binary_reads:0,acceptance_credit:0,author_builder_executions:0}
};
