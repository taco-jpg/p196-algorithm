function sha256Binary(s){const n=s.length,total=Math.ceil((n+9)/64)*64,byte=i=>i<n?s.charCodeAt(i):i===n?128:i>=total-8?Math.floor(n*8/2**(8*(total-1-i)))&255:0;const k=[],h=[];for(let p=2;k.length<64;p++){let q=true;for(let d=2;d*d<=p;d++)if(p%d===0){q=false;break;}if(q){if(h.length<8)h.push((Math.sqrt(p)%1*4294967296)|0);k.push((Math.cbrt(p)%1*4294967296)|0);}}const R=(x,n)=>(x>>>n)|(x<<(32-n)),w=[];for(let o=0;o<total;o+=64){for(let j=0;j<16;j++)w[j]=(byte(o+4*j)<<24)|(byte(o+4*j+1)<<16)|(byte(o+4*j+2)<<8)|byte(o+4*j+3);for(let j=16;j<64;j++){const x=w[j-15],y=w[j-2];w[j]=(w[j-16]+(R(x,7)^R(x,18)^(x>>>3))+w[j-7]+(R(y,17)^R(y,19)^(y>>>10)))|0;}let[A,B,C,D,E,F,G,H]=h;for(let j=0;j<64;j++){const u=(H+(R(E,6)^R(E,11)^R(E,25))+((E&F)^(~E&G))+k[j]+w[j])|0,v=((R(A,2)^R(A,13)^R(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+u)|0;D=C;C=B;B=A;A=(u+v)|0;}for(const[j,v]of[A,B,C,D,E,F,G,H].entries())h[j]=(h[j]+v)|0;}return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1Binary(s){const n=s.length,total=Math.ceil((n+9)/64)*64,w=new Int32Array(80),rot=(x,k)=>(x<<k)|(x>>>(32-k));let h0=0x67452301,h1=0xefcdab89|0,h2=0x98badcfe|0,h3=0x10325476,h4=0xc3d2e1f0|0;const byte=i=>i<n?s.charCodeAt(i):i===n?128:i>=total-8?Math.floor(n*8/2**(8*(total-1-i)))&255:0;for(let o=0;o<total;o+=64){for(let j=0;j<16;j++){const q=o+4*j;w[j]=(byte(q)<<24)|(byte(q+1)<<16)|(byte(q+2)<<8)|byte(q+3);}for(let j=16;j<80;j++)w[j]=rot(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let a=h0,b=h1,c=h2,d=h3,e=h4;for(let j=0;j<80;j++){const f=j<20?(b&c)|(~b&d):j<40?b^c^d:j<60?(b&c)|(b&d)|(c&d):b^c^d,k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6,t=(rot(a,5)+f+e+k+w[j])|0;e=d;d=c;c=rot(b,30);b=a;a=t;}h0=(h0+a)|0;h1=(h1+b)|0;h2=(h2+c)|0;h3=(h3+d)|0;h4=(h4+e)|0;}return[h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function textPin(raw){const b=unescape(encodeURIComponent(raw));return{git_blob:sha1Binary("blob "+b.length+"\0"+b),bytes:b.length,sha256:sha256Binary(b)};}
function equal(a,b){if(a===b)return true;if(a===null||b===null||typeof a!=="object"||typeof b!=="object")return false;if(Array.isArray(a)!==Array.isArray(b))return false;const ka=Object.keys(a).sort(),kb=Object.keys(b).sort();return ka.length===kb.length&&ka.every((k,i)=>k===kb[i]&&equal(a[k],b[k]));}

function sha256Text(raw){return sha256Binary(unescape(encodeURIComponent(raw)));}

const checkReturnDriverRepair = function checkReturnDriverRepair(M,H){
  const checks=[];
  const check=(name,pass,detail)=>checks.push({name,pass:!!pass,...(pass?{}:{detail})});
  const eq=(name,a,b)=>check(name,H.equal(a,b),{expected:b,actual:a});
  const pin=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256});
  const R=M.raws,A=JSON.parse(R.api_original.raw),I=JSON.parse(R.driver_inverse.raw);
  const S=JSON.parse(R.return_original_source_receipt.raw),T=JSON.parse(R.return_original_type_receipt.raw),Q=JSON.parse(R.return_original_qualified.raw),B=JSON.parse(R.return_original_batch.raw),K=JSON.parse(R.return_original_cache.raw),V=JSON.parse(R.return_original_inventory.raw),E=JSON.parse(R.return_original_type_entry.raw),P=JSON.parse(R.return_original_process.raw),Z=JSON.parse(R.return_original_consumed.raw);
  const RR=JSON.parse(R.return_root_review.raw),RA=JSON.parse(R.return_root_accepted8.raw),RH=JSON.parse(R.return_root_held.raw),C=M.current_closure;
  for(const[n,w]of Object.entries(R))eq("input identity "+n,H.textPin(w.raw),pin(w.pin));
  eq("single driver edit",I.operations.length,1);
  const o=I.operations[0];
  eq("exact old let spelling",o.before,"  let z := canonicalPredecessor (columns w) (width w) m\n");
  eq("exact explicit separator",o.after,"  let z := canonicalPredecessor (columns w) (width w) m;\n");
  eq("one added UTF8 byte",R.driver_after.pin.bytes-R.driver_before.pin.bytes,1);
  eq("whole original driver in inverse",I.before_source,R.driver_before.raw);
  eq("whole fresh driver in inverse",I.after_source,R.driver_after.raw);
  eq("forward edit",R.driver_before.raw.slice(0,o.before_start_utf16)+o.after+R.driver_before.raw.slice(o.before_start_utf16+o.before.length),R.driver_after.raw);
  eq("reverse edit",R.driver_after.raw.slice(0,o.after_start_utf16)+o.before+R.driver_after.raw.slice(o.after_start_utf16+o.after.length),R.driver_before.raw);
  eq("inverse original pin",pin(I.before),pin(R.driver_before.pin));
  eq("inverse fresh pin",pin(I.after),pin(R.driver_after.pin));
  eq("exact proof source API",A.subjects[0].source_text,R.proof_source.raw);
  eq("exact proof source identity",pin(A.subjects[0].source),pin(R.proof_source.pin));
  eq("ten complete declarations",A.own_declarations.length,10);
  const driverTypes=[...R.driver_after.raw.matchAll(/^example :\n  ([\s\S]*?)\n  := @([^\n]+)$/gm)].map(x=>({type:x[1],name:x[2]}));
  const beforeTypes=[...R.driver_before.raw.matchAll(/^example :\n  ([\s\S]*?)\n  := @([^\n]+)$/gm)].map(x=>({type:x[1],name:x[2]}));
  eq("ten complete current examples",driverTypes.length,10);
  eq("ten complete historical examples",beforeTypes.length,10);
  for(let i=0;i<A.own_declarations.length;i++){
    const d=A.own_declarations[i],rendered=d.full_type.replace(o.before,o.after);
    eq("source declaration "+d.name,R.proof_source.raw.slice(d.source_start_utf16,d.source_end_utf16),d.complete_declaration);
    check("header prefix "+d.name,d.complete_declaration.startsWith(d.header));
    eq("header hash "+d.name,H.textPin(d.header),pin(d.header_identity));
    eq("declaration hash "+d.name,H.textPin(d.complete_declaration),pin(d.declaration_identity));
    eq("original example target "+d.name,beforeTypes[i]?.name,d.qualified_name);
    eq("original complete type "+d.name,beforeTypes[i]?.type,d.full_type);
    eq("current example target "+d.name,driverTypes[i]?.name,d.qualified_name);
    eq("current complete type "+d.name,driverTypes[i]?.type,rendered);
    if(d.name!=="canonical_restart")eq("unmodified example "+d.name,driverTypes[i],beforeTypes[i]);
    else eq("separator normalization only "+d.name,driverTypes[i]?.type.replace(o.after,o.before),beforeTypes[i]?.type);
  }
  const audits=s=>[...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
  eq("original eight audit commands",audits(R.driver_before.raw),A.ordered_audits);
  eq("current eight audit commands",audits(R.driver_after.raw),A.ordered_audits);
  eq("source literal audit labels",audits(R.proof_source.raw),A.ordered_source_audit_labels);
  eq("source emitted audit names",S.printed_axioms.map(x=>x.declaration),A.ordered_audits);
  eq("eight source audit labels",A.ordered_audits.length,8);
  check("noncomputable section retained",R.driver_after.raw.includes("noncomputable section\n"));
  check("source receipts PASS",S.status==="PASS"&&S.exit_code===0);
  eq("source receipt identity",pin(S.source),pin(R.proof_source.pin));
  eq("type receipt original driver",pin(T.source),pin(R.driver_before.pin));
  check("type receipt rejected",T.status==="REJECTED"&&T.exit_code===1);
  eq("type original count",T.public_type_count,10);
  eq("type entry original driver",pin(E.source),pin(R.driver_before.pin));
  eq("type entry no proof replay",E.original_subject_proof_recompilations,0);
  eq("type entry no provider replay",E.accepted_provider_source_invocations,0);
  eq("type stdout identity",pin(T.stdout),pin(R.return_driver_failed_stdout.pin));
  eq("source stdout bytes",S.stdout.bytes,R.return_original_source_stdout.pin.bytes);
  eq("source stdout sha",S.stdout.sha256,R.return_original_source_stdout.pin.sha256);
  const errors=R.return_driver_failed_stdout.raw.split("\n").filter(x=>/error:/.test(x));
  eq("one measured driver error",errors.length,1);
  check("measured exact location and error",errors[0]?.includes("PublicTypeAudit.lean:56:17: error: unexpected token ':='; expected term"));
  eq("original source compiler invocations",S.original_invocations,1);
  eq("original dependency compile invocations",S.dependency_cache_compiler_invocations,0);
  eq("type receipt no subject proof recompilation",T.original_subject_proof_recompilations,0);
  eq("type receipt no provider compilation",T.accepted_provider_source_invocations,0);
  eq("same original limits",T.limits,E.limits);
  eq("original process source",pin(P.source),pin(R.proof_source.pin));
  eq("source consumption target",pin(Z.target.source),pin(R.proof_source.pin));
  eq("source reentry not allowed",Z.reentry_allowed,false);
  eq("qualified original receipt",Q.original,S);
  eq("qualified rejected type receipt",Q.imported_type_audit,T);
  eq("qualified status",Q.status,"IMPORT_TYPE_AUDIT_REJECTED");
  eq("qualified unusable",Q.usable_fresh_object,false);
  eq("batch exact fifth qualification",B.results[5],Q);
  eq("batch results count",B.results.length,9);
  eq("batch all sources compiled PASS",B.results.filter(x=>x.original.status==="PASS").length,9);
  eq("batch exactly eight usable objects",B.results.filter(x=>x.usable_fresh_object).length,8);
  eq("batch no uninvoked sources",B.uninvoked,[]);
  eq("batch run",B.run_id,52989664476);
  eq("batch head",B.head,"036ded3ca8fa54f2d9a86531f2096f8174026b45");
  eq("inventory run",V.run_id,B.run_id);
  eq("inventory original job",V.job_id,164068783865);
  eq("inventory head",V.head,B.head);
  eq("inventory actual member count",V.files.length,V.file_count);
  const memberMap=new Map(V.files.map(x=>[x.path,x]));
  for(const[k,path]of Object.entries(RH.original.original_members)){
    const p=RH.original.member_pins[k];
    eq("held inventory member "+k,pin(memberMap.get(path)||{}),pin(p));
  }
  for(const x of RH.original.public_types.original_members)eq("held type member "+x.path,pin(memberMap.get(x.path)||{}),pin(x.pin));
  eq("held proof source",pin(RH.original.source),pin(R.proof_source.pin));
  eq("held original object",pin(RH.original.object),pin(S.candidate_object));
  eq("inverse same held object",pin(I.original_object),pin(RH.original.object));
  eq("held status exact",RH.status,"ORIGINAL_SOURCE_PASS_TYPE_AUDIT_REJECTED_PENDING_AUDIT_ONLY_REPAIR");
  eq("held root review",pin(RH.root_review),pin(R.return_root_review.pin));
  eq("root review findings",RR.findings,[]);
  eq("root accepted eight",RA.accepted.length,8);
  eq("root held one",RA.held.length,1);
  eq("root exact held record",RA.held[0],RH.original);
  eq("root total ready providers",RA.counts.total_providers,53);
  eq("root held bytes",RA.counts.held_object_bytes,147528);
  eq("original restored45",K.restored_rows.length,45);
  eq("original verified8",K.verified_new_guard_objects.length,8);
  check("held object absent from verified ready",!K.verified_new_guard_objects.some(x=>x.module===Q.module));
  check("held object absent from accepted eight",!RA.accepted.some(x=>x.module===Q.module));
  eq("current closure 37",C.modules.length,37);
  const pool=new Map([...K.restored_rows,...RA.accepted].map(x=>[x.module,x]));
  eq("current authoritative pool53",pool.size,53);
  for(const m of C.modules){
    eq("current complete source "+m.module,H.textPin(m.source_text),pin(m.source));
    const r=pool.get(m.module);
    if(m.module===Q.module){eq("closure own held source",m.status,"ACTUAL_SOURCE_PASS_TYPE_AUDIT_REJECTED_HELD");}
    else{
      check("current dependency present "+m.module,!!r);
      eq("current dependency source "+m.module,pin(m.source),pin(r?.source||{}));
      eq("current dependency object "+m.module,pin(m.actual_object),pin(r?.object||{}));
    }
  }
  const cm=new Map(C.modules.map(x=>[x.module,x]));
  eq("retained direct defining contracts",A.direct_defining_contracts.length,25);
  for(const d of A.direct_defining_contracts){
    const m=cm.get(d.module);
    eq("defining contract source "+d.qualified_name,pin(d.source),pin(m?.source||{}));
    eq("defining contract header "+d.qualified_name,H.textPin(d.full_header),pin(d.header_identity));
    eq("defining contract body "+d.qualified_name,H.textPin(d.full_declaration),pin(d.declaration_identity));
    check("defining contract exact source substring "+d.qualified_name,m?.source_text.includes(d.full_declaration));
  }
  return {schema:"P196_RETURN_DRIVER_REPAIR_STATIC_CHECKS_V1",checks,comparisons:checks.length,findings:checks.filter(x=>!x.pass),code_execution:0,driver_execution:0,proof_replay:0,provider_replay:0,original_endpoint_requests:0};
};
function runStaticReview(material) { return checkReturnDriverRepair(material, {textPin, equal}); }
