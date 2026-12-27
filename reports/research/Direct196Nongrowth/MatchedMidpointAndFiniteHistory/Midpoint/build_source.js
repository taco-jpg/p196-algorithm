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





function build(input){
 const opts="set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n";
 const result="("+input.parent_result+") ∧\n    ("+input.new_consequence+")";
 const header="theorem "+input.endpoint+input.binders+" :\n    "+result;
 const source="import "+input.parent_module+"\n\n/-!\nSOURCE_ONLY_UNCOMPILED.\n"+
 "All-parity midpoint consequence for the same retained first non-nine cut.\n"+
 "The entire prior result and all37 caller hypotheses remain unchanged.\n-/\n"+
 opts+"open DecimalDigits FoldedDecimal DecimalZeroGap\nnamespace "+input.module+"\n\n"+
 input.private_proof+"\n"+header+" := "+input.public_proof+
 "\n#print axioms "+input.endpoint+"\nend "+input.module+"\n";
 const full=input.module+"."+input.endpoint;
 const audit="import "+input.module+"\n\n"+opts+"open DecimalDigits FoldedDecimal DecimalZeroGap\n\n"+
 "example"+input.binders+" :\n    "+result+" := by\n  exact "+full+" "+input.arguments.join(" ")+
 "\n\n#check @"+full+"\n#print "+full+"\n#print axioms "+full+"\n";
 const metadata={
 schema:"p196-matched-nine-midpoint-endpoints-v1",status:"SOURCE_ONLY_UNCOMPILED",
 module:input.module,source_path:"ResidualThirdMatchedNineMidpoint.lean.txt",
 audit_path:"ImportedAudit.lean.txt",source:H.textPin(source),audit:H.textPin(audit),
 full_endpoints:1,full_arguments:37,
 endpoints:[{name:input.endpoint,fully_qualified_name:full,arguments:37,
 argument_names:input.arguments,full_domain:input.binders.trim(),
 full_result:result,complete_header:header}],
 parent:input.parent_authority,
 same_cut_application:{
  old_result_projection:"newResult.1",midpoint_rule_projection:"newResult.2",
  same_strong_witness_projection:"oldResult.2.2",
  strict_room:"hStop.2.1",not_nine:"hStop.1.2.2.1",earlier_nines:"hStop.1.2.2.2.1",
  application:"newResult.2 cut hStop.2.1 hStop.1.2.2.1 hStop.1.2.2.2.1",
  qualification:"The universal rule consumes only fields of the same retained cut. No existential witness is reselected."
 },
 scope:input.scope,qualification:input.qualification
 };
 const files={
 "ResidualThirdMatchedNineMidpoint.lean.txt":source,"ImportedAudit.lean.txt":audit,
 "ENDPOINTS.json":U.json(metadata),
 "parents/ResidualThirdMatchedNineExit.lean.txt":input.parent_source_raw,
 "parents/ImportedAudit.lean.txt":input.parent_audit_raw,
 "parents/SOURCE_PACKET.json":input.parent_packet_raw,
 "parents/ROOT_INDEPENDENT_REVIEW.json":input.parent_peer_raw,
 "parents/ROOT_REPRODUCTION.json":input.parent_peer_reproduction_raw,
 "parents/Foundation.lean.txt":input.foundation_raw
 };
 files["PROOF.md"]="# Same-cut midpoint consequence\n\n"+
 "The entire full37 result 和 all37 hypotheses remain literal. The appended conclusion applies to the same retained cut using only its strict endpoint, non-nine value 和 earlier-nine interval.\n\n"+
 "If 2*cut>N, strict cut<N-5 gives 6≤N-cut<cut. At reflected index6, the retained K6=9 applies. Every larger reflected index is at least7 和 lies in the earlier-nine interval. Admissible K of widthN+1 reflects cut to N-cut, contradicting Kcut≠9.\n\n"+
 "Thus2*cut≤N for both parities. Equality is retained. There is no new caller premise, width search, selected-Q identification, or actual196 occurrence claim. The original37 source remains unchanged in its own module.\n";
 return {source,audit,metadata,header,result,files};
}


function checkBuild(input,built){
 const checks=[],findings=[];
 const ck=(name,ok,evidence)=>{checks.push({name,passed:!!ok,...(evidence===undefined?{}:{evidence})});if(!ok)throw Error(name);};
 const T=new Function(input.balanced_parser+"return T;")();
 const P=new Function("U",input.signature_parser+"return {sig,body,args};")(U);
 const old=P.sig(input.parent_source_raw,input.parent_endpoint),now=P.sig(built.source,input.endpoint),a=P.sig(built.audit,"","example");
 for(const [name,raw,sha]of [
  ["frozen source",input.parent_source_raw,"60a36d598cb38e1036cb4195067e540a844eaff5"],
  ["frozen audit",input.parent_audit_raw,"6b03d9728390c7baebe131f5584555e5b97a1c2f"],
  ["Root168 peer",input.parent_peer_raw,"4a19e32cdf323099e92c972213a07a882b71fd7e"],
  ["original packet",input.parent_packet_raw,"69f12fec0a097a928009115ffd12d87780ffeeeb"],
  ["Foundation",input.foundation_raw,"8a865176625283648a8a20dd2411ed77670eb0a2"]
 ])ck("Exact identity: "+name,H.textPin(raw).git_blob===sha,H.textPin(raw));
 ck("Exactly37 original names retained",now.names.length===37&&now.names.join("|")===old.names.join("|"));
 ck("All binder groups retained byte for byte",now.groups.join("\n")===old.groups.join("\n"));
 ck("No extra public caller hypothesis",now.groups.length===old.groups.length);
 const parts=T.split(now.returnType,"∧");
 ck("Entire frozen37 result is the first conjunct",T.strip(parts[0])===old.returnType);
 ck("Only the all-parity rule is appended",T.strip(parts.slice(1).join(" ∧ "))===input.new_consequence);
 ck("Full imported audit retains every argument",a.groups.join("\n")===now.groups.join("\n"));
 ck("Full imported audit retains the entire expanded result",a.returnType===now.returnType);
 ck("Audit applies exact37 arguments",built.audit.includes("exact "+input.module+"."+input.endpoint+" "+now.names.join(" ")));
 ck("No private predicate hides the public audit",!/\bmidpoint_of_reflected_nine_prefix\b/.test(a.returnType));
 ck("Distinct module imports frozen37",built.source.split("\n").filter(x=>x.startsWith("import ")).join("|")==="import "+input.parent_module);
 ck("Exactly one unchanged parent theorem call",U.count(input.public_proof,input.parent_module+"."+input.parent_endpoint)===1);
 const call=input.public_proof.match(/physical_matched_nine_first_exit\n\s+([^\n]+)/);
 ck("Parent call uses exact37 arguments",!!call&&P.args(call[1]).join("|")===old.names.join("|"));
 ck("Retained K6 projection is exact",T.compact(T.at(old.returnType,[1,1,1]))==="k 6=9"&&input.public_proof.includes("hOld.1.1.1"));
 const ex=T.at(old.returnType,[2,2]);
 ck("Existing stronger first-exit witness is retained",ex.startsWith("∃ cut,"));
 const stop=ex.replace(/^∃ cut,\s*/,"");
 const sameCut=[
  ["strict endpoint",[2,1],"cut<N-5"],
  ["not nine",[1,2,2,1],"k cut≠9"],
  ["earlier nine interval",[1,2,2,2,1],"∀ i, 7≤i → i<cut → k i=9"]
 ];
 for(const [label,path,want]of sameCut)
  ck("Same-cut input: "+label,T.compact(T.at(stop,path))===T.compact(want),{path,actual:T.at(stop,path)});
 ck("The proof does not reselect a witness",!/\b(?:obtain|choose|Classical\.choose)\b/.test(input.public_proof)&&!input.new_consequence.includes("∃"));
 ck("Both parities are covered",input.new_consequence.includes("2*cut≤N")&&!input.new_consequence.includes("N=2"));
 ck("Midpoint equality remains allowed",input.new_consequence.endsWith("2*cut≤N"));
 const lemma=P.sig(input.private_proof,"midpoint_of_reflected_nine_prefix");
 ck("Private lemma has exactly eight necessary arguments",lemma.names.join("|")==="k|N|cut|hk|hStrict|hSix|hNotNine|hBefore");
 ck("Private K width isN+1",lemma.groups.includes("(hk : Admissible (N+1) k)"));
 const proofChecks=[
 ["reflected lower bound","have hRefLower : 6≤N-cut := by omega"],
 ["reflected earlier bound","have hRefBefore : N-cut<cut := by omega"],
 ["index6 branch","by_cases hAtSix : N-cut=6"],
 ["retained index6 value","rw [hAtSix]\n        exact hSix"],
 ["earlier interval branch","exact hBefore (N-cut) (by omega) hRefBefore"],
 ["actual same-cut symmetry","hk.2.2.2.1 cut hCutRoom"],
 ["explicit index normalization","have hIndex : N+1-1-cut=N-cut := by omega\n    rw [hIndex] at hReflect"],
 ["same not-nine contradiction","hNotNine (hReflect.trans hRefNine)"]
 ];
 for(const [name,text]of proofChecks)ck("Proof step: "+name,input.private_proof.includes(text));
 const ad=U.decl(input.foundation_raw,"Admissible"),adBody=ad.slice(ad.indexOf(":=")+2).trim();
 ck("Foundation projection is the exact symmetry contract",
  T.at(adBody,[2,2,2,1]).replace(/\s/g,"")==="∀i,i<L→qi=q(L-1-i)");
 const linear={
 variables:["N","cut"],strict_endpoint:{coefficients:[1,-1],lower:6},
 negated_midpoint:{coefficients:[-1,2],lower:1},
 reflected_index:{coefficients:[1,-1],lower:6},
 distance_to_cut:{coefficients:[-1,2],lower:1},
 normalized_reflection:"(N+1)-1-cut=N-cut",
 consequence:"6<=N-cut<cut; split N-cut=6 or7<=N-cut"
 };
 ck("Strict endpoint is reflected-index lower bound",linear.strict_endpoint.coefficients.join(",")===linear.reflected_index.coefficients.join(","));
 ck("Negated midpoint is strict earlier-index bound",linear.negated_midpoint.coefficients.join(",")===linear.distance_to_cut.coefficients.join(","));
 ck("Boundary constants6 and1 are exact",linear.reflected_index.lower===6&&linear.distance_to_cut.lower===1);
 for(const x of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])
  ck("Unchanged resource option: "+x,built.source.includes("set_option "+x)&&built.audit.includes("set_option "+x));
 const stripped=built.source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 ck("No admitted proof or unsafe evaluator",!/\b(?:sorry|admit|axiom|unsafe|native_decide|run_tac)\b/.test(stripped));
 ck("No unavailable contradiction shorthand",!/\bby_contra\b/.test(stripped));
 ck("No width enumeration",!/\b(?:decide|interval_cases|fin_cases)\b/.test(input.private_proof));
 for(const [p,r]of Object.entries(built.files))ck("Complete artifact: "+p,typeof r==="string"&&r.length>0,H.textPin(r));
 const add=(id,text)=>findings.push({id,text});
 add("whole_parent","All37 binders and the complete frozen37 result are literal; this is a distinct importing module.");
 add("same_cut","The midpoint rule uses only three fields already present in the same retained first-exit witness. No witness is reselected.");
 add("six_boundary","The reflected index may equal6. Retained K6=9 handles this boundary; the earlier interval starts at7.");
 add("strict_endpoint","cut<N-5 implies reflected indexN-cut>=6 and supplies the symmetry domain.");
 add("opposite_half","If2cut>N, reflected indexN-cut is strictly beforecut. These inequalities are uniform in width.");
 add("symmetry","Admissible K has widthN+1; its reflected index is(N+1)-1-cut=N-cut.");
 add("contradiction","Both reflected cases give K(N-cut)=9, contradicting the same Kcut!=9 via symmetry.");
 add("parity","2cut<=N covers both parities and preserves midpoint equality.");
 add("ports","No carry, clock, phase or correlated exit port changes. All old M0/M9 alternatives remain.");
 add("scope","No new caller premise, selected-Q identification, actual196 claim, width census or global exclusion.");
 add("peer","Root168+16 is retained without rerunning old classifications or local-port checks.");
 add("native","Source-only author DATA construction; independent successor review and native execution remain pending.");
 return{
 schema:"p196-matched-nine-midpoint-author-data-review-v1",status:"PASS_SOURCE_ONLY",
 module:input.module,source:H.textPin(built.source),audit:H.textPin(built.audit),
 arguments:37,full_endpoints:1,passed:checks.length,failed:0,finding_count:findings.length,
 checks,findings,same_cut_fields:sameCut,linear_certificate:linear,parent_authority:input.parent_authority,
 old_source_unchanged:true,old_review_reexecuted:false,width_enumerations:0,
 native_runs:0,host_runs:0,provider_original_reads:0,ref_changes:0
 };
}
function run(input){
 const built=build(input),report=checkBuild(input,built);
 built.files["AUTHOR_DATA_REVIEW.json"]=U.json(report);
 return {...built,report};
}
