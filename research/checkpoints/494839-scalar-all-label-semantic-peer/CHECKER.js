function runReview(I,H){
 const checks=[],add=(label,pass)=>checks.push({label,pass:!!pass});
 const canon=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(canon).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";
 const same=(a,b)=>canon(a)===canon(b), norm=s=>s.replace(/\s+/g," ").trim(), pin=(s,p)=>same(H.textPin(s),p);
 const imports=s=>[...s.matchAll(/^import\s+([^\n]+)/gm)].flatMap(m=>m[1].trim().split(/\s+/));
 const audits=s=>[...s.matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>m[1]);
 const commands=s=>[...s.matchAll(/^(?:(?:private|protected)\s+)?(?:def|theorem|lemma|structure|inductive|abbrev)\s+(\S+)/gm)].map(m=>m[1]);
 function parts(d){
  const re=new RegExp("^(?:private |protected )?(?:def|theorem|lemma|structure|inductive|abbrev)\\s+"+d.name.replace(/\./g,"\\.")+"\\s*"),rest=d.full_header.replace(re,"");
  let depth=0,colon=-1;for(let i=0;i<rest.length;i++){if("({[".includes(rest[i]))depth++;if(")}]".includes(rest[i]))depth--;if(rest[i]===":"&&depth===0){colon=i;break;}}
  if(d.kind==="structure")return{binders:rest.trim(),return_type:"Type",full_type:rest.trim()?"∀ "+rest.trim()+", Type":"Type"};
  const b=colon<0?"":rest.slice(0,colon).trim(),r=colon<0?rest.trim():rest.slice(colon+1).trim();
  return{binders:b,return_type:r,full_type:b?"∀ "+b+", "+r:r};
 }
 function explicit(binders){
  const out=[];let i=0;while(i<binders.length){if(/\s/.test(binders[i])){i++;continue;}const o=binders[i],c={"(":")","{":"}","[":"]"}[o];if(!c){i++;continue;}let d=1,j=i+1;for(;j<binders.length&&d;j++){if(binders[j]===o)d++;else if(binders[j]===c)d--;}const b=binders.slice(i+1,j-1);if(o==="("){const p=b.indexOf(":");if(p>=0)out.push(...b.slice(0,p).trim().split(/\s+/));}i=j;}return out;
 }
 const A=I.api,C=I.closure,by=new Map(C.nodes.map(n=>[n.module,n]));
 add("API exact bytes",pin(JSON.stringify(A,null,2)+"\n",I.pins.api));
 add("closure exact bytes",pin(JSON.stringify(C,null,2)+"\n",I.pins.closure));
 add("API closure/inverse bindings",same(A.complete_source_closure,I.pins.closure)&&same(A.whole_addition_inverse,I.pins.inverse));
 add("API current authority",same(A.current_authority,I.pins.guard17_adoption));
 add("outside fixed Guard18",A.status==="SOURCE_ONLY_UNCOMPILED_OUTSIDE_FIXED_GUARD18"&&A.source_admission.outside_guard18&&A.source_admission.requires_future_separate_native_gate);
 add("zero execution claim",A.source_admission.source_execution===0&&A.source_admission.provider_execution===0&&A.source_admission.original_endpoint_acquisition===0);
 add("two own sources",A.subjects.length===2);
 add("21 unique modules",C.nodes.length===21&&by.size===21&&C.order.length===21&&new Set(C.order).size===21);
 add("no missing dependency",C.missing.length===0);
 add("closure exact counts",same(C.counts,{whole_modules:21,actual_providers:17,pending_external:2,own:2,project_edges:25,sdk_edges:1}));
 const actual=C.nodes.filter(n=>n.status==="ACTUAL_QUALIFIED_PROVIDER"),pending=C.nodes.filter(n=>n.status==="PENDING_EXACT_SUBJECT_PROVIDER"),own=C.nodes.filter(n=>n.status==="OWN_SOURCE_ONLY_UNCOMPILED");
 add("17 actual providers",actual.length===17);add("two pending parents",pending.length===2);add("two own uncompiled",own.length===2);
 for(const n of C.nodes){
  const p=n.module+": ";
  add(p+"whole identity",pin(n.source_text,n.source));add(p+"literal imports",same(imports(n.source_text),n.imports));add(p+"order contains module",C.order.includes(n.module));
  for(const d of n.imports){const project=d.startsWith("P196.");add(p+"edge "+d,C.edges.some(e=>e.from===n.module&&e.to===d&&e.kind===(project?"project":"sdk")));if(project)add(p+"topology "+d,by.has(d)&&C.order.indexOf(d)<C.order.indexOf(n.module));}
  const old=I.parent_closure.nodes.find(x=>x.module===n.module);if(old){add(p+"inherited source unchanged",same(n.source,old.source)&&n.source_text===old.source_text);add(p+"inherited object unchanged",same(n.object,old.object));}
  if(n.status==="ACTUAL_QUALIFIED_PROVIDER"){const au=n.authority,rows=au.pin.git_blob===I.pins.guard16_cache.git_blob?I.guard16_cache.restored_rows:au.pin.git_blob===I.pins.guard16_adoption.git_blob?I.guard16_adoption.accepted:I.guard17_adoption.accepted,r=rows.find(x=>x.module===n.module);
   add(p+"literal actual authority row",!!r&&same(au.row,r));add(p+"authority source match",!!r&&same(r.source,n.source));add(p+"authority object match",!!r&&same(r.object,n.object));add(p+"positive object size",n.object.bytes>0);
  }else{add(p+"no object claim",n.object===null);add(p+"uncompiled authority",n.status==="PENDING_EXACT_SUBJECT_PROVIDER"?n.authority.source_compiled===false:n.authority===null);}
 }
 const edges=C.nodes.flatMap(n=>n.imports.map(to=>({from:n.module,to,kind:to.startsWith("P196.")?"project":"sdk"})));
 add("exact whole import graph",same(C.edges,edges));
 const reachable=new Set();function walk(m){if(reachable.has(m))return;reachable.add(m);for(const d of by.get(m).imports)if(d.startsWith("P196."))walk(d);}for(const s of A.subjects)walk(s.module);
 add("whole closure is reachable",reachable.size===21&&C.nodes.every(n=>reachable.has(n.module)));
 function decl(d,scope,single=true){
  const n=by.get(d.module),p=scope+" "+d.qualified_name+": ";
  add(p+"supplier source",!!n&&same(d.source,n.source));add(p+"full UTF16 extent",!!n&&n.source_text.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
  add(p+"header hash",pin(d.full_header,d.header_identity));add(p+"declaration hash",pin(d.full_declaration,d.declaration_identity));add(p+"literal header",d.full_declaration.startsWith(d.full_header));
  const h=parts(d);add(p+"binders",norm(h.binders)===norm(d.binders));add(p+"result type",norm(h.return_type)===norm(d.return_type)||(d.kind==="structure"&&d.return_type===""&&!d.full_header.includes(":")&&norm(d.full_type)===norm(h.full_type)));add(p+"full type",norm(h.full_type)===norm(d.full_type));
  if(single)add(p+"single declaration extent",commands(d.full_declaration).length===1);if(d.explicit_arguments)add(p+"explicit arguments",same(explicit(h.binders),d.explicit_arguments));
 }
 for(const s of A.subjects){
  const p=s.module+": ",saved=I.subjects.find(x=>x.module===s.module),n=by.get(s.module);
  add(p+"unchanged source",saved.source_text===s.source_text&&pin(s.source_text,s.source));add(p+"unchanged driver",saved.driver_text===s.driver.source_text&&pin(s.driver.source_text,s.driver.source));
  add(p+"same closure source",n.source_text===s.source_text&&same(n.source,s.source));add(p+"single correct driver import",same(imports(s.driver.source_text),[s.module]));
  add(p+"all declarations catalogued",same(commands(s.source_text),s.declarations.map(d=>d.name)));add(p+"public projection exact",same(s.declarations.filter(d=>d.visibility==="public"),s.public_types));
  add(p+"source ordered audits",same(audits(s.source_text).map(n=>n.includes(".")?n:s.module+"."+n),s.ordered_audits));add(p+"driver ordered audits",same(audits(s.driver.source_text),s.ordered_audits));add(p+"child namespace",s.driver.source_text.includes("namespace "+s.driver.module+"\n"));
  add(p+"no unchecked proof token",!/\b(?:sorry|admit|native_decide|axiom)\b/.test(s.source_text));for(const d of s.declarations)decl(d,"own");
  const ex=[...s.driver.source_text.matchAll(/^example\b/gm)];add(p+"full example count",ex.length===s.public_types.length);
  for(let i=0;i<ex.length;i++){const start=ex[i].index,tail=s.driver.source_text.slice(start),end=tail.indexOf(":= by"),d=s.public_types[i],header=tail.slice(0,end).trim(),expected=d.full_header.replace(/^(?:def|theorem|lemma)\s+\S+/,"example");
   add(p+"driver full signature "+d.name,norm(header)===norm(expected));const next=i+1<ex.length?ex[i+1].index:s.driver.source_text.indexOf("\n#print axioms",start),block=s.driver.source_text.slice(start,next);
   add(p+"driver exact application "+d.name,block.includes("exact "+d.qualified_name+(d.explicit_arguments.length?" "+d.explicit_arguments.join(" "):"")+"\n"));
  }
 }
 add("16 own declarations",A.subjects.reduce((s,x)=>s+x.declarations.length,0)===16);add("15 public types",A.subjects.reduce((s,x)=>s+x.public_types.length,0)===15);add("10 audits",A.subjects.reduce((s,x)=>s+x.ordered_audits.length,0)===10);
 add("14562 source bytes",A.subjects.reduce((s,x)=>s+x.source.bytes,0)===14562);add("8260 driver bytes",A.subjects.reduce((s,x)=>s+x.driver.source.bytes,0)===8260);add("51 selected direct contracts",A.direct_defining_contracts.length===51);
 for(const d of A.direct_defining_contracts)decl(d,"historical selected",d.name!=="actualState");
 const corrected=I.effective_contracts.find(x=>x.name==="actualState");decl(corrected,"qualified standalone");decl(I.supplemental_contract,"supplemental acceptance");
 add("acceptance supplier was already in whole source",I.subjects[1].source_text.includes("have hm := cutInput_accepted")&&by.get(I.supplemental_contract.module).source_text.includes(I.supplemental_contract.full_declaration));
 const changed=JSON.parse(JSON.stringify(A.direct_defining_contracts[I.metadata_patch.path[1]]));for(const e of I.metadata_patch.fields){add("patch before "+e.field,same(changed[e.field],e.before));changed[e.field]=e.after;}add("patch whole forward row",same(changed,corrected));
 for(const e of [...I.metadata_patch.fields].reverse()){add("patch after "+e.field,same(changed[e.field],e.after));changed[e.field]=e.before;}add("patch whole reverse row",same(changed,A.direct_defining_contracts[I.metadata_patch.path[1]]));
 const helper=A.subjects[0].declarations.find(d=>d.name==="path_append");add("literal private helper copy",helper.full_declaration===A.private_helper_origin.full_declaration);decl(A.private_helper_origin,"private supplier");
 add("existing period reused",I.subjects[1].source_text.includes("actual_constant_cut_period M digit L q a hstock")&&!I.subjects[1].source_text.includes("fin_injective_le"));
 add("official Int constructor reduction",I.sdk.exact_definition==="def toNat : Int → Nat\n  | ofNat n   => n\n  | negSucc _ => 0");
 for(const f of I.inverse.files){const s=A.subjects.find(x=>x.module===f.module);add(f.module+": empty before",f.before.full_source===""&&pin("",f.before.pin));add(f.module+": exact after",f.after.full_source===s.source_text&&pin(f.after.full_source,f.after.pin)&&same(f.after.pin,s.source));const forward=f.before.full_source+f.after.full_source;add(f.module+": full forward",forward===s.source_text);add(f.module+": full reverse",forward.slice(f.after.full_source.length)===f.before.full_source);}
 add("no existing source changed",I.inverse.existing_sources_changed===false&&I.inverse.source_invocations===0);
 add("index API and sources",same(I.index.api,I.pins.api)&&same(I.index.source_pins,A.subjects.map(x=>x.source)));add("index drivers",same(I.index.driver_pins,A.subjects.map(x=>x.driver.source)));
 add("index closure inverse work",same(I.index.closure,I.pins.closure)&&same(I.index.inverse,I.pins.inverse)&&same(I.index.work,I.pins.work));
 add("earlier substantive review retained",A.preliminary_peer.review===I.pins.boundary_review.git_blob&&I.boundary_review.checks.open_findings===0);
 add("author checker not executed",I.execution.author_checker===0);
 for(const r of I.author_readbacks)add("remote readback "+r.path,r.pass&&same(r.pin,r.expected));
 const entries=[...I.map.entries,...I.append.entries];add("13 unique publication paths",entries.length===13&&new Set(entries.map(x=>x.path)).size===13);add("no activation publication",entries.every(e=>e.type==="blob"&&e.mode==="100644")&&I.map.includes_activation===false&&I.append.includes_activation===false);add("map append binding",same(I.append.base_map,I.pins.map));
 add("handoff source driver order",same(I.handoff.source_pins,A.subjects.map(x=>x.source))&&same(I.handoff.driver_pins,A.subjects.map(x=>x.driver.source)));add("pending parent identities",same(I.handoff.pending_parents.map(x=>x.source),pending.map(x=>x.source.git_blob)));
 add("StockCut closed peer source",I.stockcut_peer_index.source.git_blob===pending[0].source.git_blob);add("ActualPump closed peer source",I.pump_peer_index.source.git_blob===pending[1].source.git_blob);
 return{schema:"P196_SCALAR_ALL_LABEL_INDEPENDENT_STATIC_CHECKS_V1",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks,execution:I.execution};
}