// Independent immutable-source review. No Lean, provider, finite certificate, or numeric search is executed.

// Caller supplies exact artifact texts and the UTF-8 SHA/Git/deep-equality utility.

function reviewPartitionSource(input,H) {
  const checks=[], findings=[], publicHeaders=[], summary=[];
  const eq=(a,b)=>H.equal(a,b);
  const add=(id,ok,detail)=>{ const x={id,ok:!!ok};if(!ok&&detail!==undefined)x.detail=detail;checks.push(x);if(!ok)findings.push(x);};
  const compact=s=>s.replace(/\s+/g,"");
  const maskComments=s=>{let out="",depth=0,line=false,str=false,esc=false;for(let i=0;i<s.length;i++){let c=s[i],n=s[i+1];if(line){if(c==="\n"){line=false;out+="\n";}else out+=" ";continue;}if(depth){if(c==="/"&&n==="-"){depth++;out+="  ";i++;}else if(c==="-"&&n==="/"){depth--;out+="  ";i++;}else out+=c==="\n"?"\n":" ";continue;}if(str){out+=c;if(esc)esc=false;else if(c==="\\")esc=true;else if(c==='"')str=false;continue;}if(c==='"'){str=true;out+=c;}else if(c==="/"&&n==="-"){depth=1;out+="  ";i++;}else if(c==="-"&&n==="-"){line=true;out+="  ";i++;}else out+=c;}return out;};
  const parse=s=>{
    const mask=maskComments(s);
    const re=/^(private\s+)?(theorem|def|abbrev|instance|structure|end|#print)\b([^\n]*)/gm;
    const hits=[...mask.matchAll(re)], ds=[];let anonymous=0;
    for(let i=0;i<hits.length;i++){
      const m=hits[i];if(m[2]==="end"||m[2]==="#print")continue;
      const next=hits[i+1]?.index??s.length, partMask=mask.slice(m.index,next), end=partMask.search(/\s*$/);
      const raw=s.slice(m.index,m.index+end), nm=m[3].match(/^\s+([A-Za-z_][A-Za-z0-9_'.]*)/),name=nm?nm[1]:"@anonymous_instance_"+(++anonymous);
      const sep=m[2]==="theorem"?raw.search(/:=\s*by\b/):raw.indexOf(":=");
      const header=sep<0?raw:raw.slice(0,sep).trimEnd(),body=sep<0?"":raw.slice(sep+2).trim();
      ds.push({name,kind:m[2],private:!!m[1],start:m.index,raw,header,body});
    }
    return ds;
  };
  const finCases=names=>names.reduceRight((tail,n)=>"Fin.cases "+n+" ("+tail+")","fun i => Fin.elim0 i");
  const literalRows=body=>{
    const mask=maskComments(body).trim(), start=mask.indexOf("["),finish=mask.lastIndexOf("]");
    if(start<0||finish<start)throw new Error("Expected literal list");
    const s=mask.slice(start+1,finish);if(!s.trim())return 0;
    let round=0,square=0,curly=0,n=1;
    for(const c of s){if(c==="(")round++;else if(c===")")round--;else if(c==="[")square++;else if(c==="]")square--;else if(c==="{")curly++;else if(c==="}")curly--;else if(c===","&&round===0&&square===0&&curly===0)n++;}
    if(round||square||curly)throw new Error("Unbalanced literal list");
    return n;
  };
  const joinExpected=[
    "private theorem certificate_all_chunk_join {α : Type}",
    "    (xs : List α) (f : α → Bool) (start count : Nat)",
    "    (head : ((xs.drop start).take count).all f = true)",
    "    (tail : (xs.drop (start + count)).all f = true) :",
    "    (xs.drop start).all f = true := by",
    "  have hpartition := congrArg (fun ys : List α => ys.all f)",
    "    (List.take_append_drop count (xs.drop start))",
    "  rw [List.all_append] at hpartition",
    "  rw [List.drop_drop, head, tail] at hpartition",
    "  exact hpartition.symm"
  ].join("\n");
  const specs={
    seventh:{k:4,fixed:"y",free:"z",tables:{9:405,13:462,17:525},publicCount:41,audits:12,newPrivate:263},
    eighth:{k:9,fixed:"z",free:"r",tables:{9:1223,13:1941,17:2922,21:3},publicCount:54,audits:16,newPrivate:955}
  };
  for(const [label,cfg] of Object.entries(specs)){
    const old=input.sources[label].old, fresh=input.sources[label].fresh, api=input.api.subjects.find(s=>s.label===label), inv=input.inverse.subjects.find(s=>s.label===label);
    const a=parse(old),b=parse(fresh),am=new Map(a.map(x=>[x.name,x])),bm=new Map(b.map(x=>[x.name,x])),pub=a.filter(x=>!x.private);
    const changed=new Set([5,...Object.keys(cfg.tables).map(Number)].map(n=>"phase"+n+"_certificate"));
    add(label+".old_whole_identity",eq(H.textPin(old),api.original_source));
    add(label+".fresh_whole_identity",eq(H.textPin(fresh),api.source));
    add(label+".inverse_before_full",inv.before.full_source===old);
    add(label+".inverse_after_full",inv.after.full_source===fresh);
    add(label+".one_contiguous_region",inv.operations.length===1);
    let transformed=old;
    for(const op of inv.operations){add(label+".inverse_old_span",transformed.slice(op.start,op.start+op.old_text.length)===op.old_text);transformed=transformed.slice(0,op.start)+op.new_text+transformed.slice(op.start+op.old_text.length);}
    add(label+".forward_whole_equal",transformed===fresh);
    for(const op of [...inv.operations].reverse()){add(label+".inverse_new_span",transformed.slice(op.start,op.start+op.new_text.length)===op.new_text);transformed=transformed.slice(0,op.start)+op.old_text+transformed.slice(op.start+op.new_text.length);}
    add(label+".reverse_whole_equal",transformed===old);
    add(label+".public_decl_count",pub.length===cfg.publicCount);
    add(label+".public_name_order",eq(pub.map(x=>x.name),b.filter(x=>!x.private).map(x=>x.name)));
    add(label+".public_metadata_names",eq(pub.map(x=>x.name),api.public_types.map(x=>x.name)));
    add(label+".all_declarations_unique",b.length===bm.size);
    for(const d of a){
      const n=bm.get(d.name);add(label+"."+d.name+".exists",!!n);if(!n)continue;
      add(label+"."+d.name+".header_exact",d.header===n.header);
      if(!changed.has(d.name))add(label+"."+d.name+".whole_body_exact",d.raw===n.raw);
      if(!d.private)publicHeaders.push({module:api.module,name:d.name,kind:d.kind,header:d.header,header_identity:H.textPin(d.header),old_start:d.start,new_start:n.start,changed_proof:changed.has(d.name)});
    }
    const cmds=s=>s.split("\n").filter(x=>/^(?:import |open |namespace |end |set_option |#print axioms )/.test(x));
    add(label+".imports_options_namespace_audits_exact",eq(cmds(old),cmds(fresh)));
    const audits=fresh.split("\n").filter(x=>x.startsWith("#print axioms "));
    const namespace=fresh.match(/^namespace (\S+)$/m)?.[1];
    add(label+".literal_ordered_audits_exact",eq(audits,api.literal_ordered_audits));
    add(label+".ordered_audits_exact",eq(audits.map(x=>namespace+"."+x.slice("#print axioms ".length).trim()),api.audits));
    add(label+".audit_count",audits.length===cfg.audits);
    add(label+".no_admission_or_native_decide",!/\b(?:sorry|admit|axiom|native_decide)\b/.test(maskComments(fresh)));
    const added=b.filter(x=>!am.has(x.name)),expectedAdded=new Set(["certificate_all_chunk_join"]);
    add(label+".new_private_count",added.length===cfg.newPrivate,{got:added.length,expected:cfg.newPrivate});
    add(label+".all_additions_private",added.every(x=>x.private));
    add(label+".generic_chunk_join",bm.get("certificate_all_chunk_join")?.raw===joinExpected);
    const oldPhase5=am.get("phase5_certificate"), baseType=oldPhase5.header.slice(oldPhase5.header.indexOf(":")+1).trim();
    for(let k=0;k<cfg.k;k++){
      const group="partition_phase5_group_"+k;expectedAdded.add(group);
      const groupType=baseType.replace(new RegExp("\\(k : Fin "+cfg.k+"\\)\\s*"),"").replace(/\bk\b/g,"("+k+" : Fin "+cfg.k+")");
      const gh=bm.get(group);add(label+"."+group+".same_specialized_type",!!gh&&compact(gh.header)==="privatetheorem"+group+":"+compact(groupType));
      add(label+"."+group+".complete_fin19_composition",!!gh&&compact(gh.body)===compact("by\nexact "+finCases(Array.from({length:19},(_,j)=>"partition_phase5_"+k+"_"+j))));
      for(let j=0;j<19;j++){
        const name="partition_phase5_"+k+"_"+j;expectedAdded.add(name);
        const t=groupType.replace("("+cfg.fixed+" "+cfg.free+" : Fin 19)","("+cfg.free+" : Fin 19)").replace(new RegExp("\\b"+cfg.fixed+"\\b","g"),"("+j+" : Fin 19)");
        const d=bm.get(name);
        add(label+"."+name+".original_specialization",!!d&&compact(d.header)==="privatetheorem"+name+":"+compact(t));
        add(label+"."+name+".kernel_only_body",d?.body==="by\n  decide +kernel");
      }
    }
    add(label+".phase5_public_complete_fin_composition",compact(bm.get("phase5_certificate").body)===compact("by\nexact "+finCases(Array.from({length:cfg.k},(_,k)=>"partition_phase5_group_"+k))));
    const tableSummaries=[];
    for(const [ps,count] of Object.entries(cfg.tables)){
      const p=Number(ps),seam="seam"+p,check="partition_phase"+p+"_check";expectedAdded.add(check);
      const table=am.get(seam),nr=literalRows(table.body);
      add(label+"."+seam+".literal_row_count",nr===count);
      add(label+"."+seam+".literal_whole_preserved",table.raw===bm.get(seam).raw);
      const oldCert=am.get("phase"+p+"_certificate"), certType=oldCert.header.slice(oldCert.header.indexOf(":")+1).trim();
      const m=certType.match(new RegExp("^\\("+seam+"\\.all fun ([sq]) =>([\\s\\S]*)\\)=true$"));
      add(label+"."+check+".old_all_predicate_available",!!m);
      if(m){
        const varName=m[1],argType=p===9?"Nat × List Nat":"List Nat",def=bm.get(check);
        add(label+"."+check+".exact_old_argument_type",compact(def.header)===compact("private def "+check+" ("+varName+" : "+argType+") : Bool"));
        add(label+"."+check+".exact_old_predicate",compact(def.body)===compact(m[2].trim()));
      }
      const chunks=[];
      for(let start=0;start<count;start+=16){
        const n=Math.min(16,count-start),end=start+n,leaf="partition_phase"+p+"_chunk_"+start,tail="partition_phase"+p+"_tail_"+start;expectedAdded.add(leaf);expectedAdded.add(tail);
        const ld=bm.get(leaf),td=bm.get(tail);
        add(label+"."+leaf+".exact_slice",!!ld&&compact(ld.header)===compact("private theorem "+leaf+" : (("+seam+".drop "+start+").take "+n+").all "+check+" = true"));
        add(label+"."+leaf+".kernel_only",ld?.body==="by\n  decide +kernel");
        add(label+"."+tail+".exact_suffix",!!td&&compact(td.header)===compact("private theorem "+tail+" : ("+seam+".drop "+start+").all "+check+" = true"));
        add(label+"."+tail+".exact_join",!!td&&compact(td.body)===compact("by\nexact certificate_all_chunk_join "+seam+" "+check+" "+start+" "+n+"\n"+leaf+" partition_phase"+p+"_tail_"+end));
        chunks.push({start,count:n,end});
      }
      const final="partition_phase"+p+"_tail_"+count;expectedAdded.add(final);
      add(label+"."+final+".exact_exhausted_suffix",compact(bm.get(final)?.header??"")===compact("private theorem "+final+" : ("+seam+".drop "+count+").all "+check+" = true"));
      add(label+"."+final+".rfl_empty",bm.get(final)?.body==="by\n  rfl");
      add(label+".phase"+p+"_public_reuses_whole_tail",compact(bm.get("phase"+p+"_certificate").body)===compact("by\nexact partition_phase"+p+"_tail_0"));
      add(label+"."+seam+".unbroken_interval_partition",chunks[0].start===0&&chunks.at(-1).end===count&&chunks.every((c,i)=>c.count>0&&c.count<=16&&(!i||chunks[i-1].end===c.start)));
      const ap=api.partition.seams.find(x=>x.phase===p);
      add(label+"."+seam+".api_partition_exact",ap.rows===count&&eq(ap.leaves.map(x=>({start:x.start,count:x.count,end:x.end})),chunks));
      tableSummaries.push({name:seam,rows:count,chunks:chunks.length,last:chunks.at(-1)});
    }
    add(label+".only_expected_new_private_declarations",eq([...expectedAdded].sort(),added.map(x=>x.name).sort()));
    summary.push({label,module:api.module,source:api.source,original:api.original_source,public_headers:pub.length,unchanged_other_declarations:pub.length-changed.size,changed_public_proofs:changed.size,audits:audits.length,old_private_instances:a.filter(x=>x.kind==="instance").length,new_private_helpers:added.length,phase5:{groups:cfg.k,leaves:cfg.k*19,remaining_inputs_per_leaf:19*16},tables:tableSummaries});
  }
  return {schema:"P196_PURE3_OOM_PARTITION_INDEPENDENT_SOURCE_CHECKS_V1",scope:"STATIC_SOURCE_AND_PARTITION_COMPOSITION_ONLY",checks,counts:{checks:checks.length,findings:findings.length},findings,summary,publicHeaders,no_execution:{lean:0,source:0,provider:0,finite_certificate:0,numeric_reenumeration:0}};
}

function reviewPartitionMetadata(input,H) {
  const checks=[],findings=[],extentQualifications=[];
  const check=(id,ok,detail)=>{const r={id,ok:!!ok};if(!ok&&detail!==undefined)r.detail=detail;checks.push(r);if(!ok)findings.push(r);};
  const corePin=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256});
  const equal=(a,b)=>H.equal(a,b);
  const {api,inverse,evidence,providers,registry,consumption,sourceChecks,index,map}=input;
  for(const k of ["api","inverse","evidence","providers","consumption"]){
    const p=H.textPin(input.raw[k]);
    check(k+".whole_raw_expected_git",p.git_blob===input.pins[k].git_blob);
    check(k+".whole_raw_bytes_sha",equal(p,corePin(input.pins[k])));
  }
  check("registry.current_exact_binding",equal(input.registryPin,api.current_registry));
  check("registry.count1104",registry.length===1104);
  check("consumption.count803",consumption.count===803&&consumption.consumed_source_ids.length===803);
  check("consumption.no_duplicate_identity",new Set(consumption.consumed_source_ids).size===803);
  check("consumption.no_automatic_reentry",consumption.automatic_reentry_allowed===false);
  check("evidence.ledger_whole_equal",equal(evidence.consumed_ledger,consumption));
  check("evidence.current_registry_binding",equal(evidence.current_registry,api.current_registry));
  check("evidence.current_consumption_binding",equal(evidence.current_consumption,api.current_consumption));
  check("providers.current_registry_binding",equal(providers.current_registry,api.current_registry));
  check("providers.current_consumption_binding",equal(providers.current_consumption,api.current_consumption));
  check("api.inverse_whole_binding",equal(corePin(api.whole_sources_and_reverse_delta),H.textPin(input.raw.inverse)));
  check("api.providers_whole_binding",equal(corePin(api.complete_supplier_bodies_and_contracts),H.textPin(input.raw.providers)));
  check("api.evidence_whole_binding",equal(corePin(api.complete_original_evidence),H.textPin(input.raw.evidence)));
  check("limits.exact",equal(api.compiler_limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1}));
  check("api.no_execution",Object.values(api.no_execution).every(v=>v===0));
  check("api.no_activation_or_reentry",api.source_selection_or_activation_authorized===false&&api.original_source_reentry_allowed===false&&api.all_subject_sources_uninvoked===true);
  check("original_run.identity",evidence.original_run===52929802121&&evidence.original_job===163869549394);
  check("allocation_site.unknown",evidence.allocation_site==="UNKNOWN");
  check("stderr.exact_original",input.direct.stderr==="INTERNAL PANIC: out of memory\n"&&evidence.stderr.raw===input.direct.stderr);
  check("stderr.identity",equal(H.textPin(input.direct.stderr),evidence.stderr.pin));
  check("stdout.empty_original",input.direct.stdout===""&&evidence.stdout.raw===input.direct.stdout);
  check("stdout.identity",equal(H.textPin(input.direct.stdout),evidence.stdout.pin));
  const declared=new Map(sourceChecks.publicHeaders.map(x=>[x.module+"."+x.name,x]));
  for(const subject of api.subjects){
    const lab=subject.label,raw=input.sources[lab].fresh,old=input.sources[lab].old,recEntry=evidence.receipts.find(x=>x.label===lab),directReceipt=input.direct["receipt_"+lab],rec=JSON.parse(directReceipt),ns=raw.match(/^namespace (\S+)$/m)[1];
    check(lab+".receipt_exact_raw",directReceipt===recEntry.raw);
    check(lab+".receipt_pin",equal(H.textPin(directReceipt),recEntry.pin)&&equal(recEntry.pin,subject.original_receipt));
    check(lab+".receipt_parsed",equal(rec,recEntry.record));
    check(lab+".receipt_original_source",equal(rec.source,subject.original_source)&&rec.module===subject.module);
    check(lab+".original_rejected_exit_one",rec.status==="REJECTED"&&rec.exit_code===1&&rec.adoptable_object===false);
    check(lab+".original_one_invocation",rec.original_invocations===1&&rec.accepted_provider_invocations===0);
    check(lab+".original_limits",equal(rec.limits,api.compiler_limits));
    check(lab+".original_stream_pins",rec.stderr.bytes===evidence.stderr.pin.bytes&&rec.stderr.sha256===evidence.stderr.pin.sha256&&rec.stdout.bytes===evidence.stdout.pin.bytes&&rec.stdout.sha256===evidence.stdout.pin.sha256);
    check(lab+".original_is_consumed",consumption.consumed_source_ids.includes(subject.original_source.git_blob));
    check(lab+".fresh_is_unconsumed",!consumption.consumed_source_ids.includes(subject.source.git_blob));
    check(lab+".fresh_not_accepted_provider",!registry.some(r=>r.source?.git_blob===subject.source.git_blob));
    const idx=index.subjects.find(x=>x.module===subject.module);
    check(lab+".index_source_binding",equal(idx.source,subject.source)&&equal(idx.original_source,subject.original_source));
    check(lab+".index_audits",equal(idx.ordered_audits,subject.audits));
    check(lab+".index_public_count",idx.public_headers===subject.public_types.length);
    const driver=input.drivers[lab];
    check(lab+".public_type_driver_identity",equal(H.textPin(driver),subject.unchanged_public_type_audit));
    check(lab+".public_type_driver_import",driver.startsWith("import "+subject.module+"\n"));
    const driverNames=[...driver.matchAll(/:=\s*@([A-Za-z0-9_.]+)/g)].map(x=>x[1]);
    check(lab+".public_type_driver_complete_names",equal(driverNames,subject.public_types.map(x=>ns+"."+x.name)));
    for(const t of subject.public_types){
      const h=declared.get(subject.module+"."+t.name);
      check(lab+".api."+t.name+".whole_source_header_present",raw.includes(t.full_type)&&old.includes(t.full_type));
      check(lab+".api."+t.name+".body_change_flag",t.proof_body_changed===h.changed_proof);
      if(t.full_type!==h.header){
        const qualified=t.kind==="def"&&/^Gate\d+$/.test(t.name)&&t.full_type.startsWith(h.header+" :=")&&t.full_type.includes("\nprivate instance ");
        check(lab+".api."+t.name+".documented_anonymous_instance_extent",qualified);
        if(qualified)extentQualifications.push({module:subject.module,name:t.name,author_full_type:t.full_type,exact_definition_header:h.header,source_identity:subject.source,source_start:h.new_start,qualification:"Author metadata extends through the adjacent anonymous computable-instance header. The literal definition and instance are complete in the immutable whole source; this reviewer catalogue separates their headers without altering the author API."});
      } else check(lab+".api."+t.name+".type_exact",true);
    }
  }
  check("metadata.nine_anonymous_instance_extents",extentQualifications.length===9);
  check("providers.six_whole_sources",providers.providers.length===6&&providers.full_provider_contracts.whole_sources.length===6);
  const providerNames=new Set(providers.providers.map(x=>x.module));
  for(const p of providers.providers){
    check(p.module+".whole_source_identity",equal(H.textPin(p.full_source),p.source));
    const r=registry.find(x=>x.module===p.module);
    check(p.module+".exact_current_registry_row",!!r&&equal(r,p.current_registry_row));
    check(p.module+".source_import_object_binding",!!r&&equal(r.source,p.source)&&equal(r.imports,p.imports)&&equal(r.object,p.object));
    const imports=p.full_source.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7));
    check(p.module+".literal_imports",equal(imports,p.imports));
    check(p.module+".closed_dependencies",imports.every(x=>x==="Std"||providerNames.has(x)));
    const w=providers.full_provider_contracts.whole_sources.find(x=>x.module===p.module);
    check(p.module+".embedded_source_copy_exact",w?.full_source===p.full_source&&equal(w.source,p.source));
  }
  check("providers.direct_boundary_present",providerNames.has("P196.W20ScalarT240.Terminal76BoundaryAlgebra"));
  check("providers.contract_count67",providers.full_provider_contracts.public_types.length===67);
  for(const c of providers.full_provider_contracts.public_types){
    const p=providers.providers.find(x=>x.module===c.module);
    check("contract."+c.name+".source_binding",!!p&&equal(c.source,p.source));
    check("contract."+c.name+".exact_source_offset",!!p&&p.full_source.slice(c.source_start_utf16).startsWith(c.full_type));
  }
  for(const sdk of providers.sdk_contracts){
    const raw=input.sdk[sdk.whole_fetched_text_identity.git_blob];
    check(sdk.url+".exact_sdk_identity",typeof raw==="string"&&equal(H.textPin(raw),sdk.whole_fetched_text_identity));
    check(sdk.url+".version_and_custody_qualified",sdk.url.includes("/v4.19.0/")&&sdk.whole_text_identity_is_not_a_repository_custody_claim===true);
    for(const c of sdk.contracts)check(sdk.url+"."+c.pattern+".literal_contract",raw.includes(c.full_declaration));
  }
  check("author_map.count13",map.entries.length===13);
  const rawByGit=new Map();
  for(const r of Object.values(input.raw))rawByGit.set(H.textPin(r).git_blob,r);
  for(const s of Object.values(input.sources)){rawByGit.set(H.textPin(s.old).git_blob,s.old);rawByGit.set(H.textPin(s.fresh).git_blob,s.fresh);}
  let verifiedPlacements=0;
  for(const e of map.entries){if(!rawByGit.has(e.sha))continue;const p=H.textPin(rawByGit.get(e.sha));verifiedPlacements++;check("author_map."+e.path+".exact_raw",e.type==="blob"&&e.mode==="100644"&&p.git_blob===e.sha&&p.bytes===e.bytes&&p.sha256===e.sha256);}
  return {schema:"P196_PURE3_OOM_PARTITION_INDEPENDENT_BINDING_CHECKS_V1",scope:"STATIC_IMMUTABLE_RECORD_AND_SOURCE_BINDINGS_ONLY",checks,findings,counts:{checks:checks.length,findings:findings.length},extentQualifications,summary:{current_registry:1104,current_consumption:803,accepted_whole_suppliers:6,retained_supplier_contracts:67,sdk_files:4,sdk_contracts:providers.sdk_contracts.reduce((a,x)=>a+x.contracts.length,0),measured_original_rejections:2,fresh_unconsumed_sources:2,verified_author_placements:verifiedPlacements,no_source_or_api_amendment:true}};
}

function runPartitionReview(sourceInput, bindingInput, H) {

  const source = reviewPartitionSource(sourceInput, H);

  const binding = reviewPartitionMetadata({...bindingInput, sourceChecks: source}, H);

  return {source, binding};

}

