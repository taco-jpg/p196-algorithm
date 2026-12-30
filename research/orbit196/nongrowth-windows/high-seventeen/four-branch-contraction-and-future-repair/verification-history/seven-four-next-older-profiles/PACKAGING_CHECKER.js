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






const I=typeof input==="string"?JSON.parse(input):input;
const B=I.build_input,R=B.raws,O=I.outputs;
const checks=[],findings=[];
function ok(label,pass,detail=null){if(!pass)throw Error(label+" :: "+JSON.stringify(detail));checks.push({label,pass:true,...(detail===null?{}:{detail})});}
function same(a,b){return U.json(a)===U.json(b);}
function pin(raw,want,label){const got=H.textPin(raw);for(const k of ["bytes","sha256","git_blob"])ok(label+" "+k,got[k]===want[k]);return got;}
for(const[k,raw]of Object.entries(R))pin(raw,B.pins[k],"complete base "+k);
const T=JSON.parse(R.template),F=JSON.parse(R.foundation_authority),RT=JSON.parse(R.runtime_descriptor);
const C=JSON.parse(O.handoff),M=JSON.parse(O.metadata),A=JSON.parse(O.source_archive),PR=JSON.parse(R.report),AR=JSON.parse(R.author_report);
const module="P196.Direct196Nongrowth.SevenFourNextOlderProfiles",endpoint="four_nongrowing_nine_ten_eleven_profiles";
const sig=U.signature(R.source,endpoint),aud=U.signature(R.audit,"example","example");
ok("one unchanged source module",C.module.module===module&&C.scope.new_modules===1);
ok("one full22 public",C.scope.public_endpoints===1&&same(C.scope.full_arguments,[22])&&sig.names.length===22&&C.scope.explicit_arguments===22);
ok("only accepted Foundation source import",same(R.source.match(/^import .*$/gm),["import P196.Foundations.LychrelDigitSums"]));
ok("audit exact one target import",same(R.audit.match(/^import .*$/gm),["import "+module]));
ok("source unchanged literal",C.module.source.raw===R.source);pin(C.module.source.raw,C.module.source,"handoff source");
ok("audit unchanged literal",C.module.audit.raw===R.audit);pin(C.module.audit.raw,C.module.audit,"handoff audit");
ok("full metadata embedded exact",C.module.endpoint_metadata.raw===O.metadata);pin(O.metadata,C.module.endpoint_metadata,"metadata");
pin(O.source_archive,C.module.source_archive,"source archive");
ok("proposed source path exact",C.module.source_path==="work/P196/Direct196Nongrowth/SevenFourNextOlderProfiles.lean");
ok("proposed audit path exact",C.module.audit_path==="audits/SevenFourNextOlderProfiles/ImportedAudit.lean");
ok("paths explicitly unbound",C.module.path_status==="PROPOSED_PATHS_ONLY_CURRENT_COPY_RECEIPTS_UNBOUND");
ok("source preservation flags",same(C.module.preservation,{source_byte_identical:true,audit_byte_identical:true,source_edits:0,audit_edits:0}));
ok("one source and one imported axiom query",U.count(R.source,/^#print axioms /gm)===1&&U.count(R.audit,/^#print axioms /gm)===1&&C.module.axiom_reports.compile===1&&C.module.axiom_reports.audit===1);
ok("full applied audit type",sig.binderText.replace(/\s+/g,"")===aud.binderText.replace(/\s+/g,"")&&sig.returnType.replace(/\s+/g,"")===aud.returnType.replace(/\s+/g,""));
ok("all22 applied audit arguments",R.audit.includes("exact "+module+"."+endpoint+" "+sig.names.join(" ")));
ok("complete public metadata count",M.public_endpoints===1&&M.publics.length===1&&M.explicit_arguments===22&&same(M.full_arguments,[22]));
const P=M.publics[0];
ok("full qualified endpoint identity",P.name===endpoint&&P.fully_qualified_name===module+"."+endpoint);
ok("full caller names preserved",same(P.arguments,sig.names)&&P.argument_count===22);
ok("full source statement preserved",P.statement===sig.source_type&&P.header===sig.header&&P.return_type===sig.returnType);
ok("literal complete imported example",P.literal_example===R.audit.slice(aud.start,R.audit.indexOf("#print axioms",aud.start)).trimEnd()+"\n");
ok("public metadata shared exact",same(C.module.full_publics,M.publics));
const groups=sig.groups.map(g=>{const s=g.slice(1,-1),i=s.indexOf(":");return{names:s.slice(0,i).trim().split(/\s+/),type:s.slice(i+1).trim()};});
ok("all full caller types",same(P.argument_groups,groups));
ok("three conditional conclusions recorded",M.top_level_conditional_conclusions===3);
ok("following K zero remains conclusion side",!sig.binderText.includes("i+1")&&sig.returnType.includes("k i=11 → backCarry k N (i+1)=0 →"));
ok("unmodified source author metadata binding",same(M.author_metadata,H.textPin(R.metadata)));
ok("archive exactly three full UTF8 members",A.files.length===3&&A.encoding==="utf-8"&&A.status==="INACTIVE_SOURCE_ARCHIVE_ONLY");
const af=[C.module.source_path,C.module.audit_path,"ENDPOINTS.json"],ar=[R.source,R.audit,O.metadata];
A.files.forEach((f,i)=>{ok("archive path "+i,f.path===af[i]);ok("archive raw literal "+i,f.raw===ar[i]);pin(f.raw,f,"archive member "+i);});
for(const key of ["native","execution","claim","plan","ACT","cost"])ok("archive inactive "+key,A[key]===null);
ok("single existing Foundation context",C.context.length===1&&C.context[0].module==="P196.Foundations.LychrelDigitSums");
const X=C.context[0];
ok("exact accepted Foundation source",same(X.source,F.source)&&F.source.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
ok("exact accepted Foundation object",same(X.accepted_object,F.object)&&F.object.git_blob==="63f80c5d3211e3835241337b7622593246519fb3");
ok("exact copy-only authority",same(X.copy_authority,H.textPin(R.foundation_authority))&&X.copy_authority.git_blob==="13e2d761d4eebec5942198e0fe67983e635ff06e");
ok("accepted historical parent preserved",same(X.admitted_parent,F.admitted_parent));
ok("Foundation original binding matches template",same(X.source,T.context[0].source)&&same(X.accepted_object,T.context[0].accepted_object)&&same(X.copy_authority,T.context[0].copy_authority));
ok("copy only policy explicit",X.policy.includes("Copy only")&&X.policy.includes("Do not compile, replay, audit"));
ok("Foundation authority has no current copy claim",F.current_carrier===null&&F.current_copy_receipt===null&&F.current_native_execution===null);
ok("runtime is historical reference only",same(C.historical_runtime_identity,F.runtime)&&same(C.runtime_reference,H.textPin(R.runtime_descriptor)));
ok("runtime descriptor referenced exact",C.runtime_reference.git_blob==="972c878632bfa1c254125b0b30098a9bd23f99af"&&F.runtime.source_descriptor_git===C.runtime_reference.git_blob);
ok("runtime identity source pins match",RT.modules[0].source_sha256===F.source.sha256&&RT.modules[0].object_sha256===F.object.sha256);
ok("other historical descriptor module not installed",C.context.length===1&&!C.context.some(x=>x.module.includes("PrefixObstruction")));
ok("historical template identity retained",C.previous_copy_only_pattern.handoff.git_blob==="ae70958822f5a71fbdf9ca5a2e1f01fc33642b33"&&same(C.previous_copy_only_pattern.handoff,H.textPin(R.template))&&C.previous_copy_only_pattern.pattern_only===true);
ok("preparer requester existing owner",C.preparer===388&&C.requested_by===370&&C.proposed_owner===365);
ok("no source owner commit asserted",C.source_owner_commit===null);
const requiredNulls=["execution","execution_id","session","session_id","activation","claim","claim_id","plan","plan_id","execution_plan","ACT","act_id","cost","cost_binding","scope_debit","run_id","job_id","attempt_id","source_owner_commit","current_source_path","current_audit_path","current_carrier","installed_foundation_copy_receipt","installed_runtime_receipt","control","selected_cpu","target_object","original_result","admission"];
ok("complete current binding field set",same(Object.keys(C.native_bindings),requiredNulls));
for(const k of requiredNulls)ok("current native binding null "+k,C.native_bindings[k]===null);
for(const k of ["execution","claim","plan","ACT","cost","session","activation"])ok("top binding null "+k,C[k]===null);
for(const k of ["current_execution","current_claim","current_plan","current_ACT","current_cost"])ok("metadata binding null "+k,M[k]===null);
ok("exactly three proposed stage labels",C.scope.maximum_fresh_stages===3&&same(C.scope.proposed_stage_labels,["unchanged new source compile","same resulting object kernel replay","complete literal imported full22 audit"]));
ok("stages grant no authority",C.scope.stage_policy.includes("does not activate, queue, execute, retry, or authorize"));
ok("queue reconciliation exclusively owner365",C.existing_queue.status==="UNBOUND_REQUIRES_EXISTING_OWNER365_REGISTRY_RECONCILIATION"&&C.existing_queue.collision_policy.includes("Preserve all earlier failures"));
ok("no queue write or budget reset",C.existing_queue.collision_policy.includes("No queue write or budget reset"));
for(const k of ["new_execution_authority","new_execution_identity","new_native_route"])ok("accounting disabled "+k,C.accounting[k]===false);
for(const k of ["current_scope_debit","current_cost_binding","prior_attempts_binding","prior_debits_binding"])ok("unbound accounting "+k,C.accounting[k]===null);
ok("zero native preparation counts",C.accounting.preparer_native===0&&C.accounting.accepted_dependency_native===0);
ok("prior attempt existence not denied",C.accounting.preservation.includes("does not assert that no earlier attempt exists"));
ok("independent peer exact source",same(PR.source,H.textPin(R.source))&&same(PR.audit,H.textPin(R.audit)));
ok("independent568/18 bound without replay",C.independent.checks===568&&C.independent.findings===18&&PR.checks===568&&PR.findings===18&&C.independent.peer_replayed_here===false);
ok("independent exact report and complete recipe",same(C.independent.report,H.textPin(R.report))&&same(C.independent.reproduction,H.textPin(R.peer_reproduction)));
ok("author330/14 bound without replay",C.author.checks===330&&C.author.findings===14&&AR.checks===330&&AR.findings===14&&C.author.author_replayed_here===false);
ok("author exact report and complete recipe",same(C.author.report,H.textPin(R.author_report))&&same(C.author.reproduction,H.textPin(R.reproduction)));
ok("original author history exact",same(C.preserved_source_history.raw_history,JSON.parse(R.history))&&same(C.preserved_source_history.author_preexecution_assembly,H.textPin(R.history)));
ok("preserved history is preexecution only",C.preserved_source_history.raw_history.status==="NO_EXECUTION"&&C.preserved_source_history.raw_history.source_corrections===0);
ok("current source author peer corrections zero",C.preserved_source_history.source_edits===0&&C.preserved_source_history.audit_edits===0&&C.preserved_source_history.peer_corrections===0);
ok("unrelated template rejected source not attached as current history",!U.json(C.preserved_source_history).includes("a90dc1aa"));
ok("all preparation activity zero",Object.values(C.preparation_activity).every(x=>x===0)&&Object.values(B.activity).every(x=>x===0));
ok("old ledger actions zero",B.history.old_ledger_actions===0&&B.history.new_native_routes===0);
ok("handoff remains inactive",C.status==="INACTIVE_SOURCE_ONLY_NO_NEW_EXECUTION_AUTHORITY"&&C.whole_P196==="UNDECIDED");
findings.push(
 "This is one inactive source scope: one new module, one complete22-argument public endpoint, and three proposed stages.",
 "The reviewed source and complete imported audit are byte-identical; no Lean declaration or proof was rewritten.",
 "The exact UTF8 source archive contains source, audit, and complete caller metadata with literal full statement and applied example.",
 "Source and imported audit each contain one axiom query; the full22 audit application is preserved.",
 "The only project dependency is the exact accepted Foundation source/object pair under13e2 copy authority.",
 "Foundation and runtime metadata are historical references only; no binary acquisition, installed-copy receipt, compatibility replay, or dependency compile is claimed.",
 "Every current execution, session, activation, claim, plan, ACT, cost, object, result, and accounting binding remains null.",
 "Owner365 must reconcile the existing queue and every prior attempt/debit before any separate execution authorization.",
 "The existing author330/14 and independent568/18 source receipts are bound without replay.",
 "The author preexecution assembly failure and unchanged source/audit history remain preserved.",
 "No new native route, ledger update, budget reset, actual24 edit, provider request, or reference mutation occurs in this preparation.",
 "Only bounded packaging checks are performed here. No source mathematical proof or native stage is rerun."
);
return U.json({schema:"inactive-seven-four-next-older-packaging-report-v1",status:"PASS_INACTIVE_PACKAGING_ONLY",
 checks:checks.length,findings:findings.length,handoff:H.textPin(O.handoff),source_archive:H.textPin(O.source_archive),metadata:H.textPin(O.metadata),
 input_whole:H.textPin(typeof input==="string"?input:U.json(I)),check_results:checks,findings_detail:findings,
 mathematical_review_replays:0,native:0,host:0,old_ledger_actions:0,current_bindings:"ALL_NULL",proposed_owner:365});
