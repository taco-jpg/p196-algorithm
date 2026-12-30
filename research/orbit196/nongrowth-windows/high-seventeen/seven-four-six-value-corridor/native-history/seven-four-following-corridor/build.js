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






const I=input,checks=[];
function ok(label,value){if(!value)throw Error(label);checks.push({label,pass:true});}
for(const[k,v]of Object.entries(I.raws)){U.exactPin(v,I.pins[k],k);ok("exact whole "+k,true);}
const S=I.raws.source,A=I.raws.audit,M=JSON.parse(I.raws.metadata),P=JSON.parse(I.raws.parent_admission),R=JSON.parse(I.raws.peer_report);
ok("source exact",H.textPin(S).git_blob===I.expected.source);
ok("audit exact",H.textPin(A).git_blob===I.expected.audit);
ok("module exact",M.module===I.expected.module);
ok("source imports only accepted69",S.split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import "+I.expected.parent_module);
ok("accepted69 imports only Foundation",I.raws.parent_source.split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import P196.Foundations.LychrelDigitSums");
const parent=P.accepted_modules[I.expected.parent_module];
ok("parent admitted exact source/object",parent.source.computed_git_blob===I.expected.parent_source&&parent.object.computed_git_blob===I.expected.parent_object);
ok("parent completed three original stages",parent.completed_stages.join(",")==="01-compile,02-replay,03-audit");
ok("parent admission exact",H.textPin(I.raws.parent_admission).git_blob===I.expected.parent_admission);
ok("parent scoped acceptance with failure preserved",P.original_terminal_conclusion==="failure"&&P.original_failure.object_accepted===false&&P.whole_group_costs.budget_reset_or_cap_increase_authorized===false);
ok("peer exact source/audit",R.source.git_blob===I.expected.source&&R.audit.git_blob===I.expected.audit);
ok("peer counts167/18",R.checks===167&&R.findings===18&&R.source_corrections===0);
ok("peer only source status",R.status==="PASS_SOURCE_ONLY_UNCOMPILED");
const starts=[...A.matchAll(/^example\b/gm)].map(m=>m.index);
ok("two full imported examples",starts.length===2&&M.publics.length===2);
const endpoints=M.publics.map((p,n)=>{
 const sg=U.signature(S,p.name);
 ok(p.name+" full arity",sg.names.length===I.expected.arities[n]);
 ok(p.name+" full metadata header",sg.header.trim()===p.header.trim());
 const end=A.indexOf("\n#print",starts[n]),example=A.slice(starts[n],end).trimEnd()+"\n";
 const auditSig=U.signature(example.replace(/^example\b/,"theorem audit_"+n),"audit_"+n);
 ok(p.name+" whole imported type",sg.source_type===auditSig.source_type);
 ok(p.name+" all literal imported arguments",example.trimEnd().endsWith("exact "+M.module+"."+p.name+" "+sg.names.join(" ")));
 ok(p.name+" exact report command",A.includes("#print axioms "+M.module+"."+p.name));
 return{name:p.name,fully_qualified_name:M.module+"."+p.name,argument_count:sg.names.length,arguments:sg.names,statement:sg.source_type,literal_example:example};
});
ok("source2 audit2 queries",(S.match(/^#print axioms /gm)||[]).length===2&&(A.match(/^#print axioms /gm)||[]).length===2);
ok("Foundation route exact",I.existing_route.foundation_context.source.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2"&&I.existing_route.foundation_context.accepted_object.git_blob==="63f80c5d3211e3835241337b7622593246519fb3"&&I.pins.foundation_authority.git_blob==="13e2d761d4eebec5942198e0fe67983e635ff06e");
ok("same runtime pins retained",I.existing_route.runtime_identity.expected_version.includes("4.19.0")&&I.existing_route.runtime_identity.checker_commit==="e11f65c651edd58d68ba260015d2bfde5102cd7f");
const normalize=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.computed_git_blob??p.git_blob});
const endpointsRaw=U.json({schema:"p196-portable-native-endpoints-v1",status:"SOURCE_ONLY_UNCOMPILED",module:M.module,source:I.pins.source,audit:I.pins.audit,source_print_axioms:2,imported_audit_print_axioms:2,endpoints});
const handoff={
 schema:"p196-seven-four-inactive-native-handoff-v1",status:"INACTIVE_SOURCE_ONLY_NO_NEW_EXECUTION_AUTHORITY",
 repository:I.repository,preparer:388,requested_by:370,proposed_owner:365,module:{
 module:M.module,source_path:"work/P196/Direct196Nongrowth/SevenFourFollowingCorridor.lean",audit_path:"audits/SevenFourFollowingCorridor/ImportedAudit.lean",
 path_status:"PROPOSED_PATHS_ONLY_CURRENT_COPY_RECEIPTS_UNBOUND",source:{...I.pins.source,raw:S},audit:{...I.pins.audit,raw:A},endpoint_metadata:{...H.textPin(endpointsRaw),raw:endpointsRaw},full_publics:endpoints,axiom_reports:{compile:2,audit:2},
 author_metadata:I.pins.metadata,author_reproduction:I.pins.author_reproduction,preservation:{source_byte_identical:true,audit_byte_identical:true,source_edits:0,audit_edits:0}},
 scope:{new_modules:1,public_endpoints:2,full_arguments:[15,21],explicit_arguments:36,maximum_fresh_stages:3,stage_policy:"Inactive handoff only. Existing owner365 must reconcile the exact queue, source/native scope and all prior charges before authorizing source compile, official same-object kernel replay and the complete imported audit."},
 independent:{report:I.pins.peer_report,reproduction:I.pins.peer_reproduction,checks:167,findings:18,source_corrections:0,audit_corrections:0,status:R.status,peer_replayed_here:false,whole_readback:true,reviewer_history:R.reviewer_corrections},
 context:[I.existing_route.foundation_context,{module:I.expected.parent_module,source:normalize(parent.source),accepted_object:normalize(parent.object),root_admission:I.pins.parent_admission,scoped_completed_stages:parent.completed_stages,original_execution:P.execution,physical_evidence_commit:P.physical_evidence_commit,independent_native_review:P.independent_review_record,independent_runtime_review:P.independent_runtime_review_record,accepted_context_projection:P.accepted_context_projection_record,policy:"Copy the exact already accepted source/object from existing authenticated custody only. No compile/replay/audit or provider reacquisition of the accepted dependency; current installed-copy receipt remains unbound."}],
 runtime_identity:I.existing_route.runtime_identity,source_owner_commit:null,source_owner_notice:"Root370 is publishing the frozen source and peer artifacts. Exact physical owner commit/path and current installed-copy receipts must be bound by the existing execution owner before activation.",
 native_bindings:{activation:null,current_source_path:null,current_audit_path:null,installed_foundation_copy_receipt:null,installed_older69_copy_receipt:null,installed_runtime_receipt:null,control:null,selected_cpu:null,target_object:null,original_result:null},
 accounting:{preparer_native:0,accepted_dependency_native:0,new_execution_identity:false,new_execution_authority:false,prior_source_attempts:"UNBOUND: preserve and reconcile the existing owner registry, queued/active/completed attempts, all failures and source/native scope debits.",historical_parent_batch:{root_admission:I.pins.parent_admission,terminal_conclusion:P.original_terminal_conclusion,original_failure:P.original_failure,whole_group_costs:P.whole_group_costs,note:"Parent69 is admitted only as the successful prefix. Its old batch exhausted the wall budget. This handoff neither retries that batch nor resets or increases its budget."}},
 existing_queue:{status:"UNBOUND_REQUIRES_OWNER365_RECONCILIATION",no_duplicate_compile:true,no_scope_reset:true},previous_copy_only_route:I.existing_route.prior_handoff,whole_P196:"UNDECIDED"
};
ok("two exact context modules",handoff.context.length===2);
ok("all activation/object bindings unbound",Object.values(handoff.native_bindings).every(x=>x===null));
ok("no execution identity or debit reset",!handoff.accounting.new_execution_authority&&!handoff.accounting.new_execution_identity&&handoff.existing_queue.no_scope_reset);
const report=U.json({schema:"p196-seven-four-native-handoff-data-v1",status:"PASS_INACTIVE_METADATA_ONLY",checks:checks.length,check_results:checks,source:I.pins.source,audit:I.pins.audit,arities:[15,21],compile_queries:2,audit_queries:2,new_modules:1,accepted_copy_modules:2,source_mutations:0,audit_mutations:0,native:0,provider:0,host:0,ref:0,old_mathematical_replays:0});
return{handoff:U.json(handoff),endpoints:endpointsRaw,report};
