(()=>{
function sha256Binary(s){const n=s.length,total=Math.ceil((n+9)/64)*64,byte=i=>i<n?s.charCodeAt(i):i===n?128:i>=total-8?Math.floor(n*8/2**(8*(total-1-i)))&255:0;const k=[],h=[];for(let p=2;k.length<64;p++){let q=true;for(let d=2;d*d<=p;d++)if(p%d===0){q=false;break;}if(q){if(h.length<8)h.push((Math.sqrt(p)%1*4294967296)|0);k.push((Math.cbrt(p)%1*4294967296)|0);}}const R=(x,n)=>(x>>>n)|(x<<(32-n)),w=[];for(let o=0;o<total;o+=64){for(let j=0;j<16;j++)w[j]=(byte(o+4*j)<<24)|(byte(o+4*j+1)<<16)|(byte(o+4*j+2)<<8)|byte(o+4*j+3);for(let j=16;j<64;j++){const x=w[j-15],y=w[j-2];w[j]=(w[j-16]+(R(x,7)^R(x,18)^(x>>>3))+w[j-7]+(R(y,17)^R(y,19)^(y>>>10)))|0;}let[A,B,C,D,E,F,G,H]=h;for(let j=0;j<64;j++){const u=(H+(R(E,6)^R(E,11)^R(E,25))+((E&F)^(~E&G))+k[j]+w[j])|0,v=((R(A,2)^R(A,13)^R(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+u)|0;D=C;C=B;B=A;A=(u+v)|0;}for(const[j,v]of[A,B,C,D,E,F,G,H].entries())h[j]=(h[j]+v)|0;}return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1Binary(s){const n=s.length,total=Math.ceil((n+9)/64)*64,w=new Int32Array(80),rot=(x,k)=>(x<<k)|(x>>>(32-k));let h0=0x67452301,h1=0xefcdab89|0,h2=0x98badcfe|0,h3=0x10325476,h4=0xc3d2e1f0|0;const byte=i=>i<n?s.charCodeAt(i):i===n?128:i>=total-8?Math.floor(n*8/2**(8*(total-1-i)))&255:0;for(let o=0;o<total;o+=64){for(let j=0;j<16;j++){const q=o+4*j;w[j]=(byte(q)<<24)|(byte(q+1)<<16)|(byte(q+2)<<8)|byte(q+3);}for(let j=16;j<80;j++)w[j]=rot(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let a=h0,b=h1,c=h2,d=h3,e=h4;for(let j=0;j<80;j++){const f=j<20?(b&c)|(~b&d):j<40?b^c^d:j<60?(b&c)|(b&d)|(c&d):b^c^d,k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6,t=(rot(a,5)+f+e+k+w[j])|0;e=d;d=c;c=rot(b,30);b=a;a=t;}h0=(h0+a)|0;h1=(h1+b)|0;h2=(h2+c)|0;h3=(h3+d)|0;h4=(h4+e)|0;}return[h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function textPin(raw){const b=unescape(encodeURIComponent(raw));return{git_blob:sha1Binary("blob "+b.length+"\0"+b),bytes:b.length,sha256:sha256Binary(b)};}
function equal(a,b){if(a===b)return true;if(a===null||b===null||typeof a!=="object"||typeof b!=="object")return false;if(Array.isArray(a)!==Array.isArray(b))return false;const ka=Object.keys(a).sort(),kb=Object.keys(b).sort();return ka.length===kb.length&&ka.every((k,i)=>k===kb[i]&&equal(a[k],b[k]));}

function sha256Text(raw){return sha256Binary(unescape(encodeURIComponent(raw)));}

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

const run=(function guard6ControlReview(P,H,L){
 const rows=[],ck=(n,v)=>rows.push({check:n,pass:!!v}),eq=H.equal,bag=P.bag,get=p=>bag[typeof p==="string"?p:p.git_blob].raw,J=p=>JSON.parse(get(p));
 const m=J(P.manifest),s=J(P.selection),a=J(P.authority),t=J(m.public_types),b=J(m.source_bundle),iv=J(P.inverse),controller=get(P.controller),parent=get(iv.parent);
 const block=(raw,name)=>{const ls=raw.split("\n"),start=ls.findIndex(l=>l.startsWith("def "+name+"("));if(start<0)return null;let e=start+1;while(e<ls.length&&(!ls[e]||/^\s|^#/.test(ls[e])))e++;return ls.slice(start,e).join("\n").trimEnd();};
 const assign=(raw,n)=>{const v=raw.match(new RegExp("^"+n+"=(.+)$","m"));return v?JSON.parse(v[1]):undefined;};
 for(const [name,sha] of Object.entries({controller:P.controller,inverse:P.inverse,manifest:P.manifest,selection:P.selection,authority:P.authority,workflow:P.workflow,template:P.template}))ck("whole current identity "+name,eq(H.textPin(get(sha)),bag[sha].pin));
 ck("whole before literal",iv.complete_before===parent);ck("whole after literal",iv.complete_after===controller);
 let w=parent;for(const [i,o] of iv.sequential_operations.entries()){ck("forward offset "+i,w.slice(o.offset_utf16,o.offset_utf16+o.remove.length)===o.remove);w=w.slice(0,o.offset_utf16)+o.insert+w.slice(o.offset_utf16+o.remove.length);}ck("whole forward reconstructs",w===controller);
 for(const [i,o] of iv.reverse_operations.entries()){ck("reverse offset "+i,w.slice(o.offset_utf16,o.offset_utf16+o.remove.length)===o.remove);w=w.slice(0,o.offset_utf16)+o.insert+w.slice(o.offset_utf16+o.remove.length);}ck("whole reverse reconstructs",w===parent);
 ck("twelve exact controller regions",iv.sequential_operations.length===12&&iv.reverse_operations.length===12);
 const oldNames=[...parent.matchAll(/^def (\w+)\(/gm)].map(x=>x[1]),newNames=[...controller.matchAll(/^def (\w+)\(/gm)].map(x=>x[1]);
 ck("old26 new27 functions",oldNames.length===26&&newNames.length===27);
 const changed=oldNames.filter(n=>block(parent,n)!==block(controller,n));
 ck("three changed function bodies",eq(changed,["activation_guard","validate_inputs","main"]));
 ck("one additive quarantine helper",eq(newNames.filter(n=>!oldNames.includes(n)),["restore_original_guard5_quarantine"]));
 ck("23 preserved functions claimed exactly",eq(iv.preserved_functions,oldNames.filter(n=>!changed.includes(n))));
 for(const name of iv.preserved_functions)ck("literal previous function "+name,block(parent,name)===block(controller,name));
 ck("exact closed quarantine helper",block(controller,"restore_original_guard5_quarantine")===get(m.guard5_quarantine.git_blob==="36e9965d902e2fdf8ca8c58162f8cf46f0eaeb03"?P.helper:"").trimEnd());
 ck("activation filename only",block(parent,"activation_guard").replaceAll("original-guard5-ACTIVATE.json","original-guard6-ACTIVATE.json")===block(controller,"activation_guard"));
 const tail=raw=>raw.slice(raw.indexOf('if __name__ == "__main__":'));ck("whole failure emission boundary unchanged",tail(parent).length>0&&tail(parent)===tail(controller));
 ck("current manifest assignment",eq(assign(controller,"MANIFEST_PIN"),bag[P.manifest].pin));
 ck("current authority assignment",eq(assign(controller,"AUTHORITY_PIN"),bag[P.authority].pin));
 ck("disabled author status",assign(controller,"PLAN_STATUS")==="DISABLED_PREPARATION_ONLY"&&a.status==="DISABLED_PENDING_ROOT_FREEZE"&&a.execution_authorized===false);
 ck("current task",assign(controller,"TASK")===m.task&&a.task===m.task&&s.task===m.task&&m.task==="root494839-original-guard6");
 ck("authority manifest",eq(a.manifest,bag[P.manifest].pin));ck("manifest selection",eq(m.selection,bag[P.selection].pin));
 const common=["selection","counts","historical_dependency_authority","current_consumption_context","restoration","guard2_restoration","guard3_restoration","guard4_restoration","guard5_quarantine","quarantined_public_type_audit","source_reviews"];
 for(const k of common)ck("authority current field "+k,eq(m[k],a[k]));
 for(const k of ["build_order","counts","limits","restoration","guard2_restoration","guard3_restoration","guard4_restoration","guard5_quarantine","quarantined_public_type_audit","source_bundle","public_types","source_reviews"])ck("selection current field "+k,eq(m[k],s[k]));
 ck("exact manifest/selection schemas",m.schema==="P196_ORIGINAL_GUARD6_FOLLOWUP_MANIFEST_V1"&&s.schema==="P196_ORIGINAL_GUARD6_FOLLOWUP_SELECTION_V1");
 ck("same type-audited original scope",m.result_scope===a.result_scope&&a.result_scope==="ACTUAL_LEAN_SOURCE_BUILD_ORDERED_AXIOMS_AND_IMPORTED_PUBLIC_TYPES");
 ck("unchanged limits",eq(m.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1})&&eq(m.limits,a.limits));
 for(const [k,v] of Object.entries({dependency_cache_rebuild_authorized:false,source_invocations_per_identity_in_this_run:1,prior_fresh_objects_copied:17,restored_provider_compiler_invocations:0,historical_objects_copied:0,historical_registry_or_ledger_writes:0,automatic_retry_allowed:false,separate_official_object_checker:false,quarantined_original_objects_copied:1,quarantined_proof_source_recompilations:0,quarantined_imported_type_audit_invocations_max:1,prior_imported_type_audit_reexecutions:0}))ck("authority permission "+k,a[k]===v);
 const history=J(m.historical_dependency_authority),ledger=J(m.current_consumption_context);
 ck("retained historical47 reference",history.status==="ALL_47_TRANSITIVE_NONSTD_PROVIDER_PAIRS_MATCH_PREVIOUS_ACCEPTANCE"&&history.count===47&&history.records.length===47&&history.provider_native_calls===0);
 ck("retained803 context",ledger.count===803&&ledger.consumed_source_ids.length===803&&new Set(ledger.consumed_source_ids).size===803);
 const historyKeys=["restoration","guard2_restoration","guard3_restoration","guard4_restoration","guard5_quarantine"],descs=historyKeys.map(k=>J(m[k])),priors=descs.map(d=>J(d.original_manifest)),batches=descs.map(d=>J(d.batch));
 const specs=[
 {run:52932851288,head:"56565d7b06b2dcefe605af6047f0139a7272a8fd",indices:[0,1,2,3,4,5,6,7],statuses:["PASS","PASS","PASS","PASS","PASS","PASS","PASS","REJECTED"],uninvoked:[8,9,10,11,12,13,14,15,16]},
 {run:52936714817,head:"c0bf360d6f944af9b646794a78ab0c9a099430eb",indices:[0,1,2,3],statuses:["PASS","PASS","REJECTED","REJECTED"],uninvoked:[4,5,6,7]},
 {run:52939475273,head:"1b8dd7f25b463b8a494349ea2b124aa01b0043f0",indices:[0,1,2,4,5],statuses:["PASS","PASS","REJECTED","PASS","REJECTED"],uninvoked:[3]},
 {run:52943525384,head:"90d5ae85278419e111c7b13d47525efda33b7fd3",indices:[0,1,2,3,4,6],statuses:["PASS","PASS","PASS","REJECTED","PASS","PASS"],uninvoked:[5,7]},
 {run:52946897886,head:"1bb553c81dea605e3dc2f742686402beac5ced6a",indices:[0,3],statuses:["IMPORT_TYPE_AUDIT_REJECTED","REJECTED"],uninvoked:[1,2]}];
 for(let i=0;i<5;i++){const d=descs[i],p=priors[i],q=batches[i],z=specs[i];
   ck("historic"+(i+1)+" complete identity",q.run_id===z.run&&q.head===z.head&&q.attempt===1&&eq(q.manifest,d.original_manifest)&&eq(q.selection,d.original_selection));
   ck("historic"+(i+1)+" results",eq(q.results.map(x=>x.index),z.indices)&&eq(q.results.map(x=>x.status),z.statuses));
   ck("historic"+(i+1)+" no-entry indices",eq(q.uninvoked.map(x=>x.index),z.uninvoked));
   for(const x of q.uninvoked)ck("historic"+(i+1)+" explicit no-entry "+x.index,x.status==="EXPLICIT_UNINVOKED"&&x.compiler_invocations===0);
   ck("historic"+(i+1)+" runtime/limits retained",eq(p.runtime,m.runtime)&&eq(p.limits,m.limits));
   for(let k=0;k<i&&k<4;k++)ck("historic"+(i+1)+" preceding restore"+k,eq(p[historyKeys[k]],m[historyKeys[k]]));
 }
 const q=descs[4],prior5=priors[4],batch5=batches[4];
 ck("quarantine exact corrected audit",eq(q.new_driver,m.quarantined_public_type_audit));
 const entered=new Set(batches.flatMap(x=>x.results.map(r=>r.source.git_blob))),consumed=new Set(ledger.consumed_source_ids),ids=m.build_order.map(x=>x.source.git_blob);
 ck("four unique subjects",ids.length===4&&new Set(ids).size===4&&new Set(m.build_order.map(x=>x.module)).size===4);
 ck("authority source IDs",eq(ids,a.source_ids)&&eq(ids,a.new_guard_source_ids)&&eq(a.dependency_cache_source_ids,[]));
 for(const sha of ids)ck("fresh/no-entry source absent from consumed "+sha,!entered.has(sha)&&!consumed.has(sha)&&sha!==q.source.git_blob);
 const priorRows=descs.slice(0,4).flatMap(x=>x.rows),seen=new Set(priorRows.map(x=>x.module));
 ck("exact seventeen prior modules",priorRows.length===17&&seen.size===17&&!seen.has(q.module));
 ck("exact restored byte sum",priorRows.reduce((n,x)=>n+x.object.bytes,0)===23344616);
 const positions=[[0,1,2,3,4,5,6],[0,1],[0,1,4],[0,1,2,4,6]];
 for(let i=0;i<4;i++)ck("restoration"+(i+1)+" order",eq(descs[i].rows.map(x=>x.module),positions[i].map(k=>priors[i].build_order[k].module)));
 seen.add(q.module);
 ck("bundle count/bytes/schema",b.schema==="P196_ORIGINAL_GUARD6_EXACT_SOURCE_BUNDLE_V1"&&b.rows.length===4&&b.source_byte_total===35831);
 ck("source byte and audit totals",m.build_order.reduce((n,x)=>n+x.source.bytes,0)===35831&&m.build_order.reduce((n,x)=>n+x.audits.length,0)===42);
 const bodySources={};
 for(let i=0;i<4;i++){const x=m.build_order[i],z=b.rows[i],raw=z.full_source;bodySources[x.module]=raw;
   ck("source whole pin "+i,eq(H.textPin(raw),x.source)&&eq(z.source,x.source));
   ck("subject module/index/path "+i,x.index===i&&x.new_subject_index===i&&x.relative_source===x.module.replaceAll(".","/")+".lean"&&z.module===x.module&&z.role===x.role&&x.role==="new_guard_source");
   ck("source imports "+i,eq([...raw.matchAll(/^import\s+(\S+)\s*$/gm)].map(r=>r[1]),x.imports));
   for(const im of x.imports)ck("conditional import order "+i+" "+im,seen.has(im)||["Init","Std","Lean"].includes(im));
   ck("source options "+i,eq(raw.split("\n").filter(l=>l.startsWith("set_option ")),x.options));
   ck("source literal audits "+i,eq(raw.split("\n").filter(l=>l.startsWith("#print axioms ")),x.literal_ordered_audits));
   ck("no proof bypass source "+i,!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*axiom\b/m.test(raw));
   ck("source peer bound "+i,bag[x.independent_peer.git_blob]!==undefined&&eq(H.textPin(get(x.independent_peer)),x.independent_peer));
   if(i<3){const oi=[1,2,3][i],p=prior5.build_order[oi];
     ck("retained original descriptor "+i,x.original_guard5_index===oi&&eq(x.historical_guard5_descriptor,p)&&eq(x.original_guard5_source,p.source));
     for(const k of ["imports","options","audits","literal_ordered_audits"])ck("retained source interface "+i+" "+k,eq(x[k],p[k]));
     if(i<2){const u=batch5.uninvoked.find(r=>r.index===oi);ck("same explicit-uninvoked identity "+i,eq(x.source,p.source)&&eq(x.source,u.source)&&u.module===x.module&&x.original_guard5_disposition==="EXPLICIT_UNINVOKED"&&x.status==="UNCHANGED_EXPLICIT_UNINVOKED"&&x.partition==="guard5_explicit_uninvoked");}
     else {const z=J(x.measured_repair.inverse);ck("Collared exact inverse source",eq(z.prior,p.source)&&eq(z.current,x.source)&&z.complete_after===raw&&eq(H.textPin(z.complete_before),p.source));
       ck("Collared measured original streams",eq(z.measured_failure.receipt,x.measured_repair.original_receipt)&&eq(z.measured_failure.stdout,x.measured_repair.original_stdout));
       let source=z.complete_before;for(const op of z.sequential_operations){ck("Collared unique measured proof span",source.split(op.remove).length===2);source=source.replace(op.remove,op.insert);}ck("Collared whole measured proof",z.sequential_operations.length===1&&source===raw);
       const api=J(x.author_api);ck("Collared current API",eq(api.source,x.source)&&api.module===x.module&&eq(api.imports,x.imports)&&eq(api.ordered_audits,x.literal_ordered_audits));
       ck("Collared consumed predecessor only",batch5.results.find(r=>r.index===oi).status==="REJECTED"&&x.status==="FRESH_MEASURED_REPAIR_UNCOMPILED"&&x.partition==="measured_guard5_repair");
     }
   }else{const api=J(x.author_api);ck("Odd exact reviewed source/API",api.subject.module===x.module&&eq(api.subject.source,x.source)&&api.subject.source_text===raw&&eq(api.subject.imports,x.imports));
     ck("Odd ordered audit bindings",eq(api.audits.map(r=>r.command),x.literal_ordered_audits)&&eq(api.audits.map(r=>r.expected_stdout_name),x.audits));
     const peer=J(x.independent_peer);ck("Odd exact closed peer source/API",eq(peer.source,x.source)&&eq(peer.current_api,x.author_api)&&peer.status==="SOURCE_API_PEER_CLOSED_LEAN_COMPILATION_PENDING");
     ck("Odd separate source-only partition",x.status==="FRESH_NEW_SOURCE_UNCOMPILED"&&x.partition==="new_odd_nearfull_entry");
   }
   seen.add(x.module);
 }
 ck("prior123 and new60 types",t.core.rows.length===19&&eq(t.prior_guard3_passed_modules.map(x=>x.rows.length),[15,18,6])&&eq(t.prior_guard4_passed_modules.map(x=>x.rows.length),[18,9,10,16,12])&&eq(t.new_modules.map(x=>x.rows.length),[24,2,6,28]));
 ck("quarantined27 type scope",t.quarantined_module.rows.length===27&&eq(t.quarantined_module.source,q.source)&&eq(t.quarantined_driver,m.quarantined_public_type_audit));
 ck("exact four driver map",eq(t.drivers,m.new_source_public_type_audits)&&eq(m.public_type_audits_by_module,Object.fromEntries(m.build_order.map((x,i)=>[x.module,t.drivers[i]]))));
 ck("prior Core audit literal",eq(m.prior_core_public_type_audit,descs[1].prior_core_type_audit));
 ck("prior Guard3 audit literal",eq(m.prior_guard3_public_type_audits,descs[2].prior_public_type_audits));
 ck("prior Guard4 audit literal",eq(m.prior_guard4_public_type_audits,descs[3].prior_public_type_audits));
 const norm=x=>x.replace(/\s+/g," ").trim();
 const oddApi=J(m.build_order[3].author_api),oddDecls=Object.fromEntries(oddApi.own_declarations.map(r=>[r.qualified_name,r]));
 for(let i=0;i<4;i++){const x=m.build_order[i],tm=t.new_modules[i],d=t.drivers[i],raw=bodySources[x.module],driver=get(d.source);
   ck("current type module/source "+i,tm.module===x.module&&eq(tm.source,x.source));
   ck("complete type count "+i,tm.rows.length===d.public_type_count);
   ck("driver identity "+i,eq(H.textPin(driver),d.source));
   ck("driver direct source import "+i,eq([...driver.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]),[x.module]));
   ck("driver ordered audit lines "+i,eq(driver.split("\n").filter(l=>l.startsWith("#print axioms ")),d.audits.map(n=>"#print axioms "+n))&&eq(d.audits,x.audits));
   ck("driver all examples exactly counted "+i,[...driver.matchAll(/^example\s*:/gm)].length===tm.rows.length);
   ck("driver no proof bypass "+i,!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b/m.test(driver));
   for(const r of tm.rows){
     const ar=i===3?oddDecls[r.name]:null;
     const pos=ar?ar.source_start_utf16:r.source_start_utf16;
     const header=r.full_type;
     ck("full type literal source prefix "+r.name,Number.isInteger(pos)&&raw.slice(pos,pos+header.length)===header);
     if(ar)ck("Odd exact full header API "+r.name,ar.full_header===header);
     const suffix=raw.slice(pos+header.length);
     ck("complete declaration header delimiter "+r.name,/^\s*(?::=|where\b|\|)/.test(suffix));
     if(r.kind==="theorem"||r.kind==="lemma")ck("theorem full outer proof delimiter "+r.name,/^\s*:=/.test(suffix));
     const ex=r.explicit_type_audit_override||L.expectedExample(header,r);
     ck("full imported expected example "+r.name,norm(ex)===norm(r.example));
     ck("exact example included once "+r.name,driver.split(r.example.trim()).length===2);
   }
 }
 ck("Odd anonymous noncomputable scope",get(t.drivers[3].source).includes("noncomputable section\n")&&get(t.drivers[3].source).endsWith("\nend\n"));
 const corrected=get(q.new_driver.source),oldDriver=get(q.old_driver);
 ck("quarantine only noncomputable driver scope",corrected.split("noncomputable section\n\n").length===2&&corrected.endsWith("\nend\n")&&corrected.slice(0,-5).replace("noncomputable section\n\n","")===oldDriver);
 const main=block(controller,"main"),auditPos=main.indexOf('audit=import_type_audit(m["quarantined_public_type_audit"]'),readyPos=main.indexOf('ready[quarantine["module"]]'),loopPos=main.indexOf('for index,target in enumerate(m["build_order"])');
 ck("quarantine audit before readiness and source loop",auditPos>=0&&auditPos<readyPos&&readyPos<loopPos);
 ck("quarantine PASS conditional readiness only",main.includes('if audit["status"]=="PASS":\n        ready[quarantine["module"]]')&&main.includes('else:\n        quarantined_path.unlink()'));
 ck("same object post audit hash",main.includes('check(quarantined_path.read_bytes(),quarantine["object"],"Same original object after corrected audit")'));
 ck("original quarantine not rewritten",main.includes('"historical_qualification_overwritten":False'));
 ck("quarantine fresh audit counted once",main.includes("results=[];uninvoked=[];type_results=[audit]")&&main.includes('"quarantined_imported_type_audit_compiler_invocations":1'));
 for(const literal of ['blockers=[x for x in target["imports"] if x not in OFFICIAL_SDK_MODULES and x not in ready]','"status":"EXPLICIT_UNINVOKED","blocked_imports":blockers,"compiler_invocations":0','receipt=invoke_original_guard(target,m["limits"],lean,imports,index)','final["status"]="IMPORT_TYPE_AUDIT_REJECTED";dest.unlink()','if final["status"]=="PASS":\n                final["usable_fresh_object"]=True','"quarantined_original_proof_recompilations":0','"prior_core_public_type_audit_compiler_invocations":0','"prior_guard3_public_type_audit_compiler_invocations":0','"prior_guard4_public_type_audit_compiler_invocations":0','return 0 if qualification["ready"] and len(results)==m["counts"]["new_guard_sources"] and all(r["usable_fresh_object"] for r in results) else 1'])ck("main retained gate "+literal,main.includes(literal));
 ck("no original proof invoke outside selected loop",(main.match(/invoke_original_guard\(/g)||[]).length===1&&!ids.includes(q.source.git_blob));
 const template=J(P.template),workflow=get(P.workflow);
 ck("disabled template",template.status==="DISABLED_PREPARATION_ONLY"&&template.automatic_retry_allowed===false&&template.stage_commit==="ROOT_PREPARED_STAGE_COMMIT_REQUIRED");
 for(const [k,sha] of Object.entries({controller:P.controller,authority:P.authority,manifest:P.manifest,selection:P.selection,workflow:P.workflow}))ck("template exact "+k,eq(template[k],bag[sha].pin));
 ck("current workflow bootstrap pin",eq(JSON.parse(workflow.match(/^\s*CONTROLLER_PIN=(.+)$/m)[1]),bag[P.controller].pin));
 ck("current workflow activation route",workflow.includes("research/checkpoints/494839-original-guard6/ACTIVATE.json")&&workflow.includes('original-guard6-ACTIVATE.json')&&workflow.includes('original-guard6-controller.py'));
 ck("workflow no checkout or proof direct commands",!workflow.includes("actions/checkout")&&!/\brun:\s*(?:lean|lake)\b/.test(workflow));
 return {schema:"P196_GUARD6_CONTROL_INDEPENDENT_BASE_CHECKS_V1",comparisons:rows.length,rows,failures:rows.filter(x=>!x.pass),source_or_controller_execution:0,scope:"Current author code/data/type drivers, whole inverse and prior retained bodies; final author interface/map and Root freeze checked separately."};
});return P=>run(P,{textPin,equal},{expectedExample});
})()
