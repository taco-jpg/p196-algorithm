// Independent immutable-text/schema checker; no controller or proof evaluation.
function checkGuard5(controlInputs, restorationInputs) {
 const H=(()=>{
function sha256Binary(s){const n=s.length,total=Math.ceil((n+9)/64)*64,byte=i=>i<n?s.charCodeAt(i):i===n?128:i>=total-8?Math.floor(n*8/2**(8*(total-1-i)))&255:0;const k=[],h=[];for(let p=2;k.length<64;p++){let q=true;for(let d=2;d*d<=p;d++)if(p%d===0){q=false;break;}if(q){if(h.length<8)h.push((Math.sqrt(p)%1*4294967296)|0);k.push((Math.cbrt(p)%1*4294967296)|0);}}const R=(x,n)=>(x>>>n)|(x<<(32-n)),w=[];for(let o=0;o<total;o+=64){for(let j=0;j<16;j++)w[j]=(byte(o+4*j)<<24)|(byte(o+4*j+1)<<16)|(byte(o+4*j+2)<<8)|byte(o+4*j+3);for(let j=16;j<64;j++){const x=w[j-15],y=w[j-2];w[j]=(w[j-16]+(R(x,7)^R(x,18)^(x>>>3))+w[j-7]+(R(y,17)^R(y,19)^(y>>>10)))|0;}let[A,B,C,D,E,F,G,H]=h;for(let j=0;j<64;j++){const u=(H+(R(E,6)^R(E,11)^R(E,25))+((E&F)^(~E&G))+k[j]+w[j])|0,v=((R(A,2)^R(A,13)^R(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+u)|0;D=C;C=B;B=A;A=(u+v)|0;}for(const[j,v]of[A,B,C,D,E,F,G,H].entries())h[j]=(h[j]+v)|0;}return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1Binary(s){const n=s.length,total=Math.ceil((n+9)/64)*64,w=new Int32Array(80),rot=(x,k)=>(x<<k)|(x>>>(32-k));let h0=0x67452301,h1=0xefcdab89|0,h2=0x98badcfe|0,h3=0x10325476,h4=0xc3d2e1f0|0;const byte=i=>i<n?s.charCodeAt(i):i===n?128:i>=total-8?Math.floor(n*8/2**(8*(total-1-i)))&255:0;for(let o=0;o<total;o+=64){for(let j=0;j<16;j++){const q=o+4*j;w[j]=(byte(q)<<24)|(byte(q+1)<<16)|(byte(q+2)<<8)|byte(q+3);}for(let j=16;j<80;j++)w[j]=rot(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let a=h0,b=h1,c=h2,d=h3,e=h4;for(let j=0;j<80;j++){const f=j<20?(b&c)|(~b&d):j<40?b^c^d:j<60?(b&c)|(b&d)|(c&d):b^c^d,k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6,t=(rot(a,5)+f+e+k+w[j])|0;e=d;d=c;c=rot(b,30);b=a;a=t;}h0=(h0+a)|0;h1=(h1+b)|0;h2=(h2+c)|0;h3=(h3+d)|0;h4=(h4+e)|0;}return[h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function textPin(raw){const b=unescape(encodeURIComponent(raw));return{git_blob:sha1Binary("blob "+b.length+"\0"+b),bytes:b.length,sha256:sha256Binary(b)};}
function equal(a,b){if(a===b)return true;if(a===null||b===null||typeof a!=="object"||typeof b!=="object")return false;if(Array.isArray(a)!==Array.isArray(b))return false;const ka=Object.keys(a).sort(),kb=Object.keys(b).sort();return ka.length===kb.length&&ka.every((k,i)=>k===kb[i]&&equal(a[k],b[k]));}

function sha256Text(raw){return sha256Binary(unescape(encodeURIComponent(raw)));}

return {textPin,equal};})();
 const L=(()=>{
  function leanMask(raw){
    let out="",mode="",depth=0;
    for(let i=0;i<raw.length;i++){
      const c=raw[i],d=raw[i+1];
      if(mode==="line"){out+=c==="\n"?"\n":" ";if(c==="\n")mode="";continue;}
      if(mode==="str"){if(c==="\\"){out+=" ";if(i+1<raw.length){i++;out+=raw[i]==="\n"?"\n":" ";}}else{out+=c==="\n"?"\n":" ";if(c==='"')mode="";}continue;}
      if(depth){if(c==="/"&&d==="-"){out+="  ";i++;depth++;}else if(c==="-"&&d==="/"){out+="  ";i++;depth--;}else out+=c==="\n"?"\n":" ";continue;}
      if(c==="-"&&d==="-"){mode="line";out+="  ";i++;}
      else if(c==="/"&&d==="-"){depth=1;out+="  ";i++;}
      else if(c==='"'){mode="str";out+=" ";}
      else out+=c;
    }
    if(depth||mode==="str")throw Error("Unclosed Lean lexical mask");
    return out;
  }
  const allLeanDeclarations=new Map();
  function leanAudits(raw,module){
    const ls=leanMask(raw).split("\n"),stack=[],decl=new Map(),printed=[];let ns="";
    for(const l of ls){
      let t=l.match(/^\s*namespace\s+(\S+)\s*$/);
      if(t){stack.push(ns);ns=t[1].startsWith("_root_.")?t[1].slice(7):(ns?ns+".":"")+t[1];continue;}
      if(/^\s*section(?:\s+\S+)?\s*$/.test(l)){stack.push(ns);continue;}
      if(/^\s*end(?:\s+\S+)?\s*$/.test(l)){if(!stack.length)throw Error("Unmatched end "+module);ns=stack.pop();continue;}
      t=l.match(/^\s*(?:@\[[^\n]*\]\s*)?((?:(?:private|protected|noncomputable)\s+)*)(?:def|abbrev|theorem|lemma|structure|inductive|class|opaque)\s+([^\s(:{]+)/);
      if(t)decl.set((ns?ns+".":"")+t[2],/\bprivate\b/.test(t[1]));
      t=l.match(/^\s*#print axioms\s+(\S+)\s*$/);
      if(t)printed.push({literal:t[1],ns});
    }
    if(stack.length)throw Error("Unclosed scope "+module);
    for(const [name,isPrivate] of decl)allLeanDeclarations.set(name,isPrivate);
    return printed.map(p=>{
      let ns=p.ns,candidates=[];while(ns){candidates.push(ns+"."+p.literal);ns=ns.includes(".")?ns.slice(0,ns.lastIndexOf(".")):"";}
      candidates.push(p.literal.replace(/^_root_\./,""));const found=candidates.find(x=>allLeanDeclarations.has(x));
      if(!found)throw Error("Audit declaration unresolved "+module+" "+p.literal);
      return allLeanDeclarations.get(found)?"_private."+module+".0."+found:found;
    });
  }
  function topToken(raw,token){
    const masked=leanMask(raw);let d=0;
    for(let i=0;i<masked.length;i++){
      if(!d&&masked.startsWith(token,i))return i;
      if("({[".includes(masked[i]))d++;else if(")}]".includes(masked[i]))d--;
    }return -1;
  }
  function header(raw,row){
    let chunk=raw.slice(row.source_start_utf16);
    let ends=[topToken(chunk,":="),topToken(chunk," where"),topToken(chunk,"\n  |")].filter(x=>x>=0);
    if(!ends.length)throw Error("Missing declaration delimiter "+row.name);
    return chunk.slice(0,Math.min(...ends)).trimEnd().replace(/^@\[[^\n]*\]\s*/,"");
  }
  function expectedExample(full,row){
    if(row.name==="P196.OriginalArithmeticGuard.Word")return "example : Type := @"+row.name;
    let tail=full.replace(/^(?:(?:noncomputable|protected)\s+)?(?:def|abbrev|theorem|lemma|structure|inductive)\s+[^\s(:{]+\s*/,"");
    let p=topToken(tail,":");if(p<0)throw Error("Missing result type "+row.name);
    let bs=tail.slice(0,p).trim(),res=tail.slice(p+1).trim();
    return "example : "+(bs?"∀ "+bs+", ":"")+res+" := @"+row.name;
  }

return {header};})();
 const restoration=(function(P,H){
 const out=[],eq=H.equal,ck=(n,v)=>{out.push({check:n,pass:!!v});},j=p=>JSON.parse(P.available[typeof p==="string"?p:p.git_blob]);
 const pin=(n,s,p)=>ck(n,eq(H.textPin(s),p)),pick=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256});
 const block=(raw,name)=>{const ls=raw.split("\n"),s=ls.findIndex(l=>l.startsWith("def "+name+"("));if(s<0)return null;let e=s+1;while(e<ls.length&&(!ls[e]||/^\s|^#/.test(ls[e])))e++;return ls.slice(s,e).join("\n").trimEnd();};
 const inv=JSON.parse(P.inverse),d=JSON.parse(P.descriptor),I=j(d.original_cloud_inventory),b=j(d.batch),c=j(d.fresh_cache_manifest),a=j(d.root_acceptance),m=j(d.original_manifest);
 ck("parent identity",H.textPin(P.parent).git_blob==="d94e4036cfc7675e577eac12bdb9c87aa8073836");
 ck("new helper identity",H.textPin(P.helper).git_blob==="994654f6b47e61a48a876b738e50ebfd75339218");
 ck("helper complete before",inv.complete_before.trimEnd()===block(P.parent,"restore_original_guard3_passes"));
 ck("helper complete after",inv.complete_after===P.helper);
 let fw=inv.complete_before;
 for(const [i,o] of inv.operations.entries()){ck("helper forward span "+i,fw.slice(o.offset,o.offset+o.before.length)===o.before);fw=fw.slice(0,o.offset)+o.after+fw.slice(o.offset+o.before.length);}
 ck("helper whole forward",fw===P.helper);
 for(const [i,o] of [...inv.operations].reverse().entries()){ck("helper inverse span "+i,fw.slice(o.offset,o.offset+o.after.length)===o.after);fw=fw.slice(0,o.offset)+o.before+fw.slice(o.offset+o.after.length);}
 ck("helper whole reverse",fw===inv.complete_before);ck("43 helper edits",inv.operations.length===43);
 ck("historical restorer literal",block(P.controller,"restore_original_guard3_passes")===block(P.parent,"restore_original_guard3_passes"));
 ck("new restorer literal",block(P.controller,"restore_original_guard4_passes")===P.helper.trimEnd());
 ck("no compiler or subprocess call in new helper",!/\b(?:invoke|invoke_original_guard|imported_type_audit|install_runtime|subprocess)\s*(?:\(|\.)/.test(P.helper));
 ck("one artifact body request",P.helper.split('download("https://api.github.com/').length===2);
 ck("all 60 required text pins available",P.required.length===60&&P.required.every(x=>Object.hasOwn(P.available,x.pin.git_blob)));
 for(const [i,x] of P.required.entries())pin("exact required text "+i,P.available[x.pin.git_blob],x.pin);
 ck("inventory 218",I.files.length===218&&I.counts.files===218);
 ck("inventory decoded and published",I.all_decoded_byte_identities_verified===true&&I.all_raw_blobs_published===true);
 ck("inventory unique paths",new Set(I.files.map(x=>x.path)).size===218);
 const files=new Map(I.files.map(x=>[x.path,pick(x)]));
 const ctr={};for(const [k,x] of Object.entries(d.archive_control_members)){ck("control inventory "+k,eq(files.get(x.path),x.pin));pin("control raw "+k,P.available[x.pin.git_blob],x.pin);ctr[k]=j(x.pin);}
 ck("exact original run",eq(d.original_run,{run_id:52943525384,job_id:163915349359,head:"90d5ae85278419e111c7b13d47525efda33b7fd3",attempt:1}));
 ck("exact artifact id-size-digest",d.artifact.id===18319254833&&d.artifact.bytes===1285461&&d.artifact.sha256==="d2ca8533f697a3ff464c18b67da1e880e57693b0a2cde3cd3fc3e82d3240991d");
 ck("batch run",b.run_id===d.original_run.run_id&&b.head===d.original_run.head&&b.attempt===1);
 ck("batch inputs",eq(b.manifest,d.original_manifest)&&eq(b.selection,d.original_selection));
 ck("partition indices",eq(b.results.map(x=>x.index),[0,1,2,3,4,6])&&eq(b.uninvoked.map(x=>x.index),[5,7]));
 ck("partition statuses",eq(b.results.map(x=>x.status),["PASS","PASS","PASS","REJECTED","PASS","PASS"])&&b.uninvoked.every(x=>x.status==="EXPLICIT_UNINVOKED"&&x.compiler_invocations===0));
 ck("source versus restored entry counts",b.source_compiler_invocations===6&&b.new_guard_source_compiler_invocations===6&&b.dependency_cache_compiler_invocations===0&&b.restored_provider_compiler_invocations===0&&b.prior_fresh_objects_copied===12);
 ck("original cache",c.rows.length===0&&c.verified_new_guard_objects.length===5&&c.dependency_compiler_invocations===0&&c.copied_dependency_count===12);
 for(const k of ["controller","manifest","selection"])ck("original activation "+k,eq(ctr.activation[k],d["original_"+k]));
 ck("original authority-activation",eq(ctr.activation.authority,d.archive_control_members.authority.pin));
 for(const k of ["manifest","selection"])ck("original authority "+k,eq(ctr.authority[k],d["original_"+k]));
 const ready=new Set(c.restored_rows.map(x=>x.module));ck("twelve prior modules",ready.size===12);
 const allowed=new Set(["propext","Classical.choice","Quot.sound"]);
 function audit(raw){const r=[];const re=/^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$/gm;for(const z of raw.matchAll(re))r.push({declaration:z[1],axioms:z[2]===undefined?[]:z[2].split(",").map(x=>x.trim()).filter(Boolean)});return r;}
 ck("five successful rows",eq(d.rows.map(x=>x.index),[0,1,2,4,6]));
 for(const [p,r] of d.rows.entries()){
  const tag="source"+r.index+" ",br=b.results.find(x=>x.index===r.index),ar=a.accepted.find(x=>x.index===r.index);
  ck(tag+"original target",eq(r.original_target,m.build_order[r.index]));ck(tag+"original receipt",eq(r.original_receipt,br.original));ck(tag+"qualified receipt",eq(r.qualified_receipt,br));ck(tag+"cache row",eq(r.fresh_cache_row,c.verified_new_guard_objects[p]));
  ck(tag+"cache module",r.fresh_cache_row.module===r.module);ck(tag+"cache source",eq(r.fresh_cache_row.fresh.source,r.source));ck(tag+"cache object",eq(r.fresh_cache_row.fresh.object,r.object));
  ck(tag+"Root acceptance",!!ar&&eq(ar.source,r.source)&&eq(ar.object,r.object)&&eq(ar.receipt,r.member_pins.receipt)&&eq(ar.qualified_receipt,r.member_pins.qualified_receipt));
  for(const [k,path] of Object.entries(r.archive_members)){ck(tag+"member "+k,eq(files.get(path),r.member_pins[k]));if(k!=="object")pin(tag+"raw "+k,P.available[r.member_pins[k].git_blob],r.member_pins[k]);}
  const raw=k=>P.available[r.member_pins[k].git_blob],rec=j(r.member_pins.receipt),q=j(r.member_pins.qualified_receipt),co=j(r.member_pins.consumed),st=j(r.member_pins.process_started);
  pin(tag+"source body",raw("source"),r.source);ck(tag+"literal imports",eq([...raw("source").matchAll(/^import\s+([^\s]+)\s*$/gm)].map(x=>x[1]),r.imports));
  ck(tag+"successful receipt",rec.status==="PASS"&&q.status==="PASS"&&rec.exit_code===0&&rec.adoptable_object===true&&q.usable_fresh_object===true);
  ck(tag+"receipt identity",eq(rec,r.original_receipt)&&eq(q,r.qualified_receipt)&&eq(rec.source,r.source)&&eq(rec.candidate_object,r.object));
  ck(tag+"original limits",eq(rec.limits,m.limits)&&eq(co.limits,m.limits));
  ck(tag+"original entry counts",rec.original_invocations===1&&rec.new_guard_source_compiler_invocations===1&&rec.dependency_cache_compiler_invocations===0);
  for(const k of ["stdout","stderr"]){const z=H.textPin(raw(k));ck(tag+"receipt "+k,eq({bytes:z.bytes,sha256:z.sha256},rec[k]));}
  ck(tag+"empty stderr",raw("stderr")==="");
  const aud=audit(raw("stdout"));ck(tag+"ordered audited names",eq(aud.map(x=>x.declaration),r.audits));ck(tag+"axiom receipt",eq(aud,rec.printed_axioms));ck(tag+"allowed axioms",aud.every(x=>x.axioms.every(y=>allowed.has(y))));
  ck(tag+"consumption before entry",co.status==="CONSUMED_BEFORE_PROCESS_ENTRY"&&co.reentry_allowed===false&&eq(co.target,r.original_target)&&co.role==="new_guard_source");
  ck(tag+"actual command",co.command.length===6&&eq(co.command.slice(1,4),["-j","1","-o"])&&co.command[5]===r.original_target.relative_source&&co.command[4].endsWith("/"+r.module.split(".").at(-1)+".olean"));
  ck(tag+"actual process",st.module===r.module&&eq(st.source,r.source)&&st.role==="new_guard_source"&&st.dependency_cache_compiler_invocations===0&&st.new_guard_source_compiler_invocations===1&&Number.isInteger(st.pid)&&st.pid>0);
  ck(tag+"dependency order",r.imports.every(x=>x==="Std"||ready.has(x)));ck(tag+"no module overwrite",!ready.has(r.module));ready.add(r.module);
  ck(tag+"restored position",r.restored_index===p+12);ck(tag+"no source followup",r.source_compiler_calls_in_followup===0);
 }
 ck("five passed imported-type receipts",eq(d.prior_public_type_audits.map(x=>x.original_index),[0,1,2,4,6])&&eq(d.prior_public_type_audits.map(x=>x.receipt.public_type_count),[18,9,10,16,12]));
 ck("batch imported-type evidence",b.imported_type_audit_compiler_invocations===5&&eq(b.imported_type_audit_results,d.prior_public_type_audits.map(x=>x.receipt)));
 for(const ca of d.prior_public_type_audits){
  const tag="type"+ca.original_index+" ",r=ca.receipt,br=b.results.find(x=>x.index===ca.original_index);
  for(const [k,path]of Object.entries(ca.archive_members)){ck(tag+"member "+k,eq(files.get(path),ca.member_pins[k]));if(k!=="object")pin(tag+"raw "+k,P.available[ca.member_pins[k].git_blob],ca.member_pins[k]);}
  const raw=k=>P.available[ca.member_pins[k].git_blob],en=j(ca.member_pins.entry);
  ck(tag+"whole receipt",eq(j(ca.member_pins.receipt),r)&&eq(br.imported_type_audit,r));
  ck(tag+"PASS and limits",r.status==="PASS"&&r.exit_code===0&&eq(r.limits,m.limits)&&r.public_type_count===ca.descriptor.public_type_count);
  ck(tag+"no source reexecution",r.accepted_provider_source_invocations===0&&r.original_subject_proof_recompilations===0&&r.separate_official_object_checker===false);
  pin(tag+"source driver",raw("source"),ca.descriptor.source);ck(tag+"source receipt",eq(r.source,ca.descriptor.source));
  for(const k of ["stdout","stderr"])pin(tag+"receipt "+k,raw(k),r[k]);
  ck(tag+"empty stderr",raw("stderr")==="");const aud=audit(raw("stdout"));ck(tag+"ordered labels",eq(aud.map(x=>x.declaration),ca.descriptor.audits));ck(tag+"axiom receipt",eq(aud,r.printed_axioms));ck(tag+"allowed axioms",aud.every(x=>x.axioms.every(y=>allowed.has(y))));
  ck(tag+"entry identity",eq(en.source,ca.descriptor.source)&&eq(en.command,r.command)&&eq(en.limits,m.limits));
  ck(tag+"entry scope",en.accepted_provider_source_invocations===0&&en.original_subject_proof_recompilations===0&&en.automatic_retry_allowed===false);
 }
 ck("47 original source audits",d.rows.reduce((s,r)=>s+r.audits.length,0)===47);
 ck("65 original public types",d.prior_public_type_audits.reduce((s,r)=>s+r.receipt.public_type_count,0)===65);
 ck("five object bytes",d.rows.reduce((s,r)=>s+r.object.bytes,0)===2560040);ck("17 total ready",ready.size===17);
 ck("explicit copy-only scope",d.followup_provider_compiler_calls===0&&d.historical_registry_or_ledger_writes===0&&d.historical_original37_object_identity_claim===false);
 return {comparisons:out.length,failures:out.filter(x=>!x.pass),checks:out,execution:{source:0,provider:0,controller:0,artifact_requests:0}};
})(restorationInputs,H);
 const control=(function(P,H,L){
 const out=[],eq=H.equal,ck=(n,v)=>out.push({check:n,pass:!!v}),pin=(n,raw,p)=>ck(n,eq(H.textPin(raw),p)),j=x=>JSON.parse(x),A=P.available;
 const block=(raw,name)=>{const ls=raw.split("\n"),s=ls.findIndex(l=>l.startsWith("def "+name+"("));if(s<0)return null;let e=s+1;while(e<ls.length&&(!ls[e]||/^\s|^#/.test(ls[e])))e++;return ls.slice(s,e).join("\n").trimEnd();};
 function inverse(n,z,before,after,ops){ck(n+" complete before",z.complete_before===before);ck(n+" complete after",z.complete_after===after);let w=before;for(const [i,o]of ops.entries()){ck(n+" forward span "+i,w.slice(o.offset,o.offset+o.before.length)===o.before);w=w.slice(0,o.offset)+o.after+w.slice(o.offset+o.before.length);}ck(n+" whole forward",w===after);for(const [i,o]of [...ops].reverse().entries()){ck(n+" reverse span "+i,w.slice(o.offset,o.offset+o.after.length)===o.after);w=w.slice(0,o.offset)+o.before+w.slice(o.offset+o.after.length);}ck(n+" whole reverse",w===before);}
 const m=j(P.manifest),s=j(P.selection),a=j(P.authority),t=j(P.types),b=j(P.bundle),i=j(P.interface),api=j(P.api),idx=j(P.index);
 inverse("controller",j(P.inverse),P.parent,P.controller,j(P.inverse).sequential_operations);
 inverse("workflow",j(P.workflowInverse),P.parentWorkflow,P.workflow,j(P.workflowInverse).operations);
 const oldnames=[...P.parent.matchAll(/^def (\w+)\(/gm)].map(x=>x[1]),newnames=[...P.controller.matchAll(/^def (\w+)\(/gm)].map(x=>x[1]);
 const changed=oldnames.filter(n=>block(P.parent,n)!==block(P.controller,n));
 ck("25 parent functions",oldnames.length===25);ck("26 current functions",newnames.length===26);ck("exact changed functions",eq(changed,["activation_guard","validate_inputs","main"]));
 for(const n of oldnames.filter(n=>!changed.includes(n)))ck("literal inherited function "+n,block(P.parent,n)===block(P.controller,n));
 ck("only new fourth restorer",eq(newnames.filter(n=>!oldnames.includes(n)),["restore_original_guard4_passes"]));
 ck("activation filename only",block(P.parent,"activation_guard").replaceAll("original-guard4-ACTIVATE.json","original-guard5-ACTIVATE.json")===block(P.controller,"activation_guard"));
 const tail=x=>x.slice(x.indexOf('if __name__ == "__main__":'));ck("literal process failure boundary",tail(P.parent)!==""&&tail(P.parent)===tail(P.controller));
 for(const [k,raw] of Object.entries({controller:P.controller,manifest:P.manifest,selection:P.selection,authority:P.authority,workflow:P.workflow,activation_template:P.template}))pin("interface "+k,raw,i.pins[k]);
 const assignment=(raw,n)=>{const z=new RegExp("^"+n+"=(.+)$","m").exec(raw);return z&&z[1];};
 for(const [n,value]of [["TASK","root494839-original-guard5"],["WORKFLOW_PATH",".github/workflows/research-494839-original-guard5-once.yml"],["CHECKPOINT_ROOT","research/checkpoints/494839-original-guard5"],["PLAN_STATUS","DISABLED_PREPARATION_ONLY"]])ck("current assignment "+n,JSON.parse(assignment(P.controller,n))===value);
 ck("controller exact manifest pin",eq(j(assignment(P.controller,"MANIFEST_PIN")),H.textPin(P.manifest)));
 ck("controller exact authority pin",eq(j(assignment(P.controller,"AUTHORITY_PIN")),H.textPin(P.authority)));
 ck("explicit current schemas",m.schema==="P196_ORIGINAL_GUARD5_FOLLOWUP_MANIFEST_V1"&&s.schema==="P196_ORIGINAL_GUARD5_FOLLOWUP_SELECTION_V1"&&t.schema==="P196_ORIGINAL_GUARD5_PUBLIC_TYPE_CONTRACTS_V1"&&b.schema==="P196_ORIGINAL_GUARD5_EXACT_SOURCE_BUNDLE_V1");
 ck("task and scope",m.task===s.task&&s.task===a.task&&a.task===i.task&&m.result_scope===a.result_scope);
 ck("fixed limits",eq(m.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1})&&eq(m.limits,a.limits)&&eq(m.limits,s.limits));
 for(const k of ["selection","counts","historical_dependency_authority","current_consumption_context","restoration","guard2_restoration","guard3_restoration","guard4_restoration","source_reviews"])ck("authority field "+k,eq(m[k],a[k]));
 for(const k of ["build_order","counts","limits","restoration","guard2_restoration","guard3_restoration","guard4_restoration","source_bundle","public_types","source_reviews"])ck("selection field "+k,eq(m[k],s[k]));
 pin("manifest selection pin",P.selection,m.selection);pin("manifest source bundle",P.bundle,m.source_bundle);pin("manifest public types",P.types,m.public_types);
 ck("disabled authority",a.status==="DISABLED_PENDING_ROOT_FREEZE"&&a.execution_authorized===false);
 for(const k of ["dependency_cache_rebuild_authorized","automatic_retry_allowed","separate_official_object_checker"])ck("authority false "+k,a[k]===false);
 for(const k of ["restored_provider_compiler_invocations","historical_objects_copied","historical_registry_or_ledger_writes","prior_imported_type_audit_reexecutions"])ck("authority zero "+k,a[k]===0);
 ck("authority source limits",a.source_invocations_per_identity_in_this_run===1&&a.prior_fresh_objects_copied===17);
 ck("history only",P.historical.status==="ALL_47_TRANSITIVE_NONSTD_PROVIDER_PAIRS_MATCH_PREVIOUS_ACCEPTANCE"&&P.historical.count===47&&P.historical.records.length===47&&P.historical.provider_native_calls===0);
 ck("803 historical unique consumed",P.ledger.count===803&&P.ledger.consumed_source_ids.length===803&&new Set(P.ledger.consumed_source_ids).size===803);
 const prior=[P.r1,P.r2,P.r3,P.r4],batches=prior.map(x=>j(A[x.batch.git_blob])),manifests=prior.map(x=>j(A[x.original_manifest.git_blob]));
 const runids=[52932851288,52936714817,52939475273,52943525384],heads=["56565d7b06b2dcefe605af6047f0139a7272a8fd","c0bf360d6f944af9b646794a78ab0c9a099430eb","1b8dd7f25b463b8a494349ea2b124aa01b0043f0","90d5ae85278419e111c7b13d47525efda33b7fd3"];
 const ind=[[0,1,2,3,4,5,6,7],[0,1,2,3],[0,1,2,4,5],[0,1,2,3,4,6]],sts=[["PASS","PASS","PASS","PASS","PASS","PASS","PASS","REJECTED"],["PASS","PASS","REJECTED","REJECTED"],["PASS","PASS","REJECTED","PASS","REJECTED"],["PASS","PASS","PASS","REJECTED","PASS","PASS"]];
 for(let k=0;k<4;k++){
  const r=prior[k],batch=batches[k],pm=manifests[k];
  ck("prior "+k+" same runtime",eq(pm.runtime,m.runtime));ck("prior "+k+" same limits",eq(pm.limits,m.limits));
  ck("prior "+k+" run identity",batch.run_id===runids[k]&&batch.head===heads[k]&&batch.attempt===1);
  ck("prior "+k+" exact input pins",eq(batch.manifest,r.original_manifest)&&eq(batch.selection,r.original_selection));
  ck("prior "+k+" result indices",eq(batch.results.map(x=>x.index),ind[k]));ck("prior "+k+" result status",eq(batch.results.map(x=>x.status),sts[k]));
  ck("prior "+k+" copy-only descriptor",r.followup_provider_compiler_calls===0&&r.historical_registry_or_ledger_writes===0&&r.historical_original37_object_identity_claim===false);
  pin("prior "+k+" descriptor",A[m[["restoration","guard2_restoration","guard3_restoration","guard4_restoration"][k]].git_blob],m[["restoration","guard2_restoration","guard3_restoration","guard4_restoration"][k]]);
 }
 ck("same previous restoration pointers",eq(manifests[3].restoration,m.restoration)&&eq(manifests[3].guard2_restoration,m.guard2_restoration)&&eq(manifests[3].guard3_restoration,m.guard3_restoration));
 const restored=prior.flatMap(r=>r.rows),seen=new Set(restored.map(r=>r.module)),entered=new Set(batches.flatMap(z=>z.results.map(x=>x.source.git_blob))),consumed=new Set(P.ledger.consumed_source_ids);
 ck("17 unique restored modules",seen.size===17&&restored.length===17);
 ck("17 object byte total",restored.reduce((z,r)=>z+r.object.bytes,0)===23344616);
 ck("242 original source audits",restored.reduce((z,r)=>z+r.audits.length,0)===242);
 const targets=m.build_order,ids=targets.map(x=>x.source.git_blob);
 ck("four exact current source identities",eq(ids,["17176b4bdfd78391adb319c1f1188b84f23479ec","70f9791df463a7b9dbf9f6eb8dcea8c7e1a0ff88","f82ffde3287d38a9c95c71f4a4800c94059a71f1","aca33c0617cf91f79deac1aeb78a511f8cf11e33"]));
 ck("four unique new subjects",targets.length===4&&new Set(ids).size===4&&new Set(targets.map(x=>x.module)).size===4);
 ck("no consumed or entered subject",ids.every(x=>!entered.has(x)&&!consumed.has(x)));
 ck("authority identities",eq(ids,a.source_ids)&&eq(ids,a.new_guard_source_ids)&&eq(a.dependency_cache_source_ids,[]));
 ck("totals equal interface",eq(m.counts,i.counts)&&eq(m.counts,api.counts)&&eq(m.counts,idx.counts));
 ck("exact source totals",targets.reduce((z,r)=>z+r.source.bytes,0)===23718&&targets.reduce((z,r)=>z+r.audits.length,0)===24&&targets.reduce((z,r)=>z+r.public_type_count,0)===59);
 ck("whole source carrier",b.rows.length===4&&b.source_byte_total===23718);
 for(const [k,x]of targets.entries()){
  const name="subject"+k+" ",body=b.rows[k].full_source,br=b.rows[k],oldk=[3,5,7][k],previous=k<3?manifests[3].build_order[oldk]:null;
  pin(name+"whole source",body,x.source);ck(name+"module and role",x.index===k&&x.new_subject_index===k&&x.role==="new_guard_source"&&x.relative_source===x.module.replaceAll(".","/")+".lean");
  ck(name+"whole carrier binding",br.module===x.module&&eq(br.source,x.source)&&br.role===x.role);
  ck(name+"literal imports",eq([...body.matchAll(/^import\s+([^\s]+)\s*$/gm)].map(r=>r[1]),x.imports));ck(name+"topological imports",x.imports.every(n=>seen.has(n)||n==="Std"));
  ck(name+"options",eq(body.split("\n").filter(l=>l.startsWith("set_option ")),x.options));
  ck(name+"literal audit commands",eq(body.split("\n").filter(l=>l.startsWith("#print axioms ")),x.literal_ordered_audits));
  ck(name+"no proof bypass",!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*axiom\b/m.test(body));
  if(k<3){
   ck(name+"historical target exact",eq(x.historical_guard4_descriptor,previous));ck(name+"historical index",x.original_guard4_index===oldk&&eq(x.original_guard4_source,previous.source));
   for(const key of ["imports","options","audits","literal_ordered_audits"])ck(name+"retained "+key,eq(x[key],previous[key]));
   if(k===0){
    const inv=j(A[x.measured_repair.inverse.git_blob]);inverse("NFA3",inv,A[previous.source.git_blob],body,inv.sequential_operations);
    ck("NFA Python-character offset compatibility",[...inv.complete_before,...inv.complete_after].every(c=>c.codePointAt(0)<=65535));
    ck(name+"fresh measured partition",x.status==="FRESH_MEASURED_REPAIR_UNCOMPILED"&&x.partition==="measured_guard4_repair"&&x.original_guard4_disposition==="REJECTED");
    ck(name+"old rejected evidence",batches[3].results.find(r=>r.index===oldk).status==="REJECTED");
    ck(name+"closed source peer",x.independent_peer.git_blob==="241e19cefc5f88f6c65402f9a75281bb3b3745dd");
   }else{
    const u=batches[3].uninvoked.find(r=>r.index===oldk);ck(name+"exact no-entry source",u.status==="EXPLICIT_UNINVOKED"&&u.compiler_invocations===0&&eq(u.source,x.source)&&eq(previous.source,x.source));
    ck(name+"no-entry current status",x.status==="UNCHANGED_EXPLICIT_UNINVOKED"&&x.partition==="guard4_explicit_uninvoked"&&x.original_guard4_disposition==="EXPLICIT_UNINVOKED");
   }
  }else{
   const capi=j(A[x.author_api.git_blob]),num=P.r3.rows.find(r=>r.module==="P196.OriginalArithmeticGuard.Numeric");
   ck(name+"Collared exact source API",eq(capi.source,x.source)&&capi.module===x.module&&eq(capi.imports,x.imports)&&eq(capi.ordered_audits,x.literal_ordered_audits));
   ck(name+"Collared same actual Numeric",eq(capi.dependency.source,num.source)&&eq(capi.dependency.object,num.object));
   ck(name+"Collared fresh peer",x.status==="FRESH_NEW_SOURCE_UNCOMPILED"&&x.partition==="new_collared_nine"&&x.independent_peer.git_blob==="c6f37d6455c4559fd7e9d184a1ffb27d63a168f9");
  }
  seen.add(x.module);
 }
 ck("59 types four counts",eq(t.new_modules.map(x=>x.rows.length),[27,24,2,6])&&t.core.rows.length===19&&eq(t.prior_guard3_passed_modules.map(x=>x.rows.length),[15,18,6])&&eq(t.prior_guard4_passed_modules.map(x=>x.rows.length),[18,9,10,16,12]));
 ck("prior Core19 unchanged",eq(m.prior_core_public_type_audit,P.r2.prior_core_type_audit));
 ck("prior Guard3 39 unchanged",eq(m.prior_guard3_public_type_audits,P.r3.prior_public_type_audits));
 ck("prior Guard4 65 unchanged",eq(m.prior_guard4_public_type_audits,P.r4.prior_public_type_audits));
 ck("driver descriptors exact",eq(m.new_source_public_type_audits,t.drivers));
 ck("driver module map exact",eq(m.public_type_audits_by_module,Object.fromEntries(targets.map((x,k)=>[x.module,t.drivers[k]]))));
 const oldT=j(P.parentTypes);
 ck("Core type catalogue literal",eq(t.core,oldT.core));ck("39 prior type catalogue literal",eq(t.prior_guard3_passed_modules,oldT.prior_guard3_passed_modules));
 for(const z of t.prior_guard4_passed_modules)ck("65 preserved catalogue "+z.module,eq(z,oldT.new_modules.find(r=>r.module===z.module)));
 for(const [k,z]of t.new_modules.entries()){
  const target=targets[k],driver=t.drivers[k],raw=A[driver.source.git_blob],body=b.rows[k].full_source,tag="types"+k+" ";
  ck(tag+"subject binding",z.module===target.module&&eq(z.source,target.source));pin(tag+"driver bytes",raw,driver.source);
  ck(tag+"driver count",driver.public_type_count===z.rows.length&&target.public_type_count===z.rows.length);
  ck(tag+"ordered driver audits",eq(raw.split("\n").filter(l=>l.startsWith("#print axioms ")),driver.audits.map(n=>"#print axioms "+n)));
  ck(tag+"no proof bypass",!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b/m.test(raw));
  ck(tag+"one intended import",eq([...raw.matchAll(/^import\s+([^\s]+)\s*$/gm)].map(x=>x[1]),[target.module]));
  for(const [n,r]of z.rows.entries()){
   ck(tag+"complete source header "+n,L.header(body,r)===r.full_type);
   ck(tag+"exact imported example "+n,raw.includes(r.example.trimEnd()));
   ck(tag+"qualified endpoint "+n,r.example.includes("@"+r.name));
  }
  ck(tag+"example count",raw.split("\n").filter(x=>x.startsWith("example ")).length===z.rows.length);
  if(k===1||k===2)ck(tag+"unchanged source/type row catalogue",eq(z,oldT.new_modules.find(r=>r.module===z.module)));
 }
 const di=j(P.dataInverse),docRaw={"SELECTION.json":P.selection,"MANIFEST.json":P.manifest,"AUTHORITY.json":P.authority,"SOURCE_BUNDLE.json":P.bundle,"PUBLIC_TYPE_CONTRACTS.json":P.types};
 for(const d of di.documents){pin("data inverse old "+d.name,d.complete_before,d.before);pin("data inverse new "+d.name,d.complete_after,d.after);ck("data current exact "+d.name,d.complete_after===docRaw[d.name]);inverse("data "+d.name,d,d.complete_before,d.complete_after,[d.operation]);const before=j(d.complete_before),after=j(d.complete_after),changed=[...new Set([...Object.keys(before),...Object.keys(after)])].filter(k=>!eq(before[k],after[k]));ck("declared changed data fields "+d.name,eq(changed.sort(),[...d.changed_top_level_fields].sort()));}
 const F=j(P.freeze),fa=j(P.frozenAuthority);
 for(const [k,raw]of Object.entries({controller:P.controller,authority:P.authority,workflow:P.workflow})){ck("freeze exact before "+k,F.complete_before[k]===raw);pin("freeze before pin "+k,raw,F.before_pins[k]);}
 for(const [k,raw]of Object.entries({controller:P.frozenController,authority:P.frozenAuthority,workflow:P.frozenWorkflow})){ck("freeze exact after "+k,F.complete_after[k]===raw);pin("freeze after pin "+k,raw,F.after_pins[k]);}
 ck("authority two-field freeze",eq(Object.keys(a).filter(k=>!eq(a[k],fa[k])).sort(),["execution_authorized","status"])&&Object.keys(a).length===Object.keys(fa).length&&fa.status==="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"&&fa.execution_authorized===true);
 const replaceLine=(raw,n,v)=>raw.replace(new RegExp("^"+n+"=.+$","m"),n+"="+v);
 let fc=replaceLine(P.controller,"PLAN_STATUS",JSON.stringify("ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"));fc=replaceLine(fc,"AUTHORITY_PIN",JSON.stringify(H.textPin(P.frozenAuthority)));
 ck("controller exact two assignments",fc===P.frozenController);
 ck("workflow exact frozen pin",P.workflow.replace(/^(\s*)CONTROLLER_PIN=.+$/m,(_,spaces)=>spaces+"CONTROLLER_PIN="+JSON.stringify(H.textPin(P.frozenController)))===P.frozenWorkflow);
 for(const n of newnames)ck("freeze literal function "+n,block(P.frozenController,n)===block(P.controller,n));
 const tmp=j(P.template);ck("disabled activation template",tmp.status!=="ROOT_ACTIVATED"&&tmp.automatic_retry_allowed===false);
 ck("no ACTIVATE in map",P.map.every(x=>!x.path.endsWith("/ACTIVATE.json")));
 ck("46 unique mapped paths",P.map.length===46&&new Set(P.map.map(x=>x.path)).size===46);
 for(const [n,e]of P.map.entries()){ck("map mode/type "+n,e.mode==="100644"&&e.type==="blob");ck("map sha pin "+n,e.sha===e.pin.git_blob);pin("map whole bytes "+n,A[e.sha],e.pin);}
 const needed=[["CONTROLLER.py",H.textPin(P.controller).git_blob],["AUTHORITY.json",H.textPin(P.authority).git_blob],["MANIFEST.json",H.textPin(P.manifest).git_blob],["SELECTION.json",H.textPin(P.selection).git_blob]];
 for(const [suffix,p]of needed)ck("map current "+suffix,P.map.some(e=>e.path.endsWith("/"+suffix)&&e.sha===p));
 ck("map correct workflow",P.map.some(e=>e.path===i.workflow_path&&e.sha===H.textPin(P.workflow).git_blob));
 for(const x of targets)ck("map selected source "+x.index,P.map.some(e=>e.sha===x.source.git_blob&&e.path.endsWith(x.relative_source+".txt")));
 const main=block(P.controller,"main");
 ck("restore before runtime",main.indexOf("restore_original_guard4_passes")<main.indexOf("install_runtime"));
 ck("actual entry only target loop",main.includes('for index,target in enumerate(m["build_order"]):')&&main.includes('receipt=invoke_original_guard(target,m["limits"],lean,imports,index)'));
 ck("blocked imports no invocation",main.includes('"status":"EXPLICIT_UNINVOKED"')&&main.includes("uninvoked.append(row);continue"));
 ck("audit before ready",main.indexOf("audit=import_type_audit")<main.indexOf('ready[target["module"]]'));
 ck("audit failure removes object",main.includes('final["status"]="IMPORT_TYPE_AUDIT_REJECTED";dest.unlink()'));
 ck("old123 audits preserved",["prior_core_type_audit","prior_guard3_type_audit","prior_guard4_type_audit"].every(n=>block(P.controller,"validate_inputs").includes('"'+n+"_reexecutions"+'":0')));
 return {comparisons:out.length,failures:out.filter(x=>!x.pass),checks:out,execution:{source:0,provider:0,controller:0,artifact_requests:0,refs:0}};
})(controlInputs,H,L);
 return {comparisons:restoration.comparisons+control.comparisons,failures:[...restoration.failures,...control.failures],restoration,control};
}
