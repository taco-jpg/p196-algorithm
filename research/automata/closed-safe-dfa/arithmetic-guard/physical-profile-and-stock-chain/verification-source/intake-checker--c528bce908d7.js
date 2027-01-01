function checkGuard27Intake(I,H){
 const checks=[],eq=(name,a,b)=>checks.push({name,pass:H.equal(a,b)}),ok=(name,p)=>checks.push({name,pass:!!p});
 const pin=p=>p?({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}):null;
 const at=(x,path)=>path.reduce((v,k)=>v==null?undefined:v[k],x);
 const J=n=>JSON.parse(I[n].raw), flat=x=>JSON.parse(JSON.stringify(x)), fields=(x,ks)=>Object.fromEntries(ks.map(k=>[k,x[k]]));
 for(const [n,w]of Object.entries(I)){eq("Whole input "+n,H.textPin(w.raw),pin(w.pin));ok("Whole input readback "+n,w.readback===true);}
 const m=J("manifest"),sel=J("selection"),a=J("authority"),g=J("current_dependency_bindings"),own=J("current_owner_qualification"),ct=J("current_consumption_context"),prev=J("previous_consumption_context"),types=J("public_types"),bundle=J("source_bundle"),intake=J("intake");
 const ptypes=J("parent_public_types"),pm=J("original_manifest"),parentPeer=J("parent_closed_peer");
 const b=J("authority_batch"),cache=J("authority_cache"),ad=J("authority_adoption");
 eq("Parent whole review status",parentPeer.status,"CLOSED_EXACT_CURRENT_INTAKE_AND_ROOT_FREEZE_NATIVE_PENDING");
 eq("Parent whole review manifest",pin(parentPeer.subject.manifest),pin(I.original_manifest.pin));
 eq("Parent whole review controller",pin(parentPeer.subject.controller),pin(I.parent_controller.pin));
 eq("Parent whole review zero findings",parentPeer.open_findings,[]);
 const ma=flat(m),ss=flat(sel);delete ma.schema;delete ma.selection;delete ss.schema;delete ss.status;
 eq("Selection literal manifest fields",ss,ma);
 const shared=["selection","counts","limits","runtime","prior_descriptor","saved_carrier_catalog","restoration_helper","adopted_guard25_helper","adopted_guard25_descriptor","adopted_guard25_retention","adopted_guard26_helper","adopted_guard26_descriptor","adopted_guard26_retention","guard26_consumption_snapshot","current_owner_qualification","guard23_snapshot","guard24_consumption_snapshot","guard25_consumption_snapshot","current_consumption_context","source_bundle","public_types","current_dependency_bindings","source_reviews","workflow_path","checkpoint_root","activation_path","global_qualification_policy","owner_freeze"];
 for(const k of shared)eq("Authority same "+k,a[k],m[k]);
 eq("Disabled authority",fields(a,["status","execution_authorized"]),{status:"DISABLED_AWAITING_ROOT_FREEZE",execution_authorized:false});
 eq("Limits unchanged",m.limits,pm.limits);eq("Limits exact",m.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1});eq("Official runtime unchanged",m.runtime,pm.runtime);
 eq("No cache rebuild",a.dependency_cache_rebuild_authorized,false);eq("No cache source selection",a.dependency_cache_source_ids,[]);
 for(const k of ["new_external_carrier_objects_copied","new_external_archive_acquisitions","root361_new_full_public_type_credit","restored_provider_compiler_invocations","prior_imported_type_audit_reexecutions","old_archive_downloads","old_original_endpoint_requests","historical_registry_or_ledger_writes"])eq("Zero execution authority "+k,a[k],0);
 eq("No automatic retry",a.automatic_retry_allowed,false);eq("One invocation per new identity",a.source_invocations_per_identity_in_this_run,1);
 eq("Current context prior exact",ct.prior_context,pin(I.previous_consumption_context.pin));eq("Prior count exact",ct.prior_count,prev.count);eq("Prior count934",prev.count,934);
 eq("Two actual entries",ct.entered_guard26_count,2);eq("Consumption count936",ct.count,936);eq("Consumption complete exact append",ct.excluded_source_ids,prev.excluded_source_ids.concat(ct.entered_guard26.map(r=>r.source.git_blob)));
 eq("Consumption identities unique",new Set(ct.excluded_source_ids).size,936);
 for(const key of ["batch","adoption","observation","inventory"])eq("Consumption original "+key,ct["guard26_"+key],pin(I["authority_"+key].pin));
 for(const [key,w]of Object.entries(m.guard26_consumption_snapshot))eq("Snapshot actual "+key,w,pin(I["authority_"+key].pin));
 eq("Original source invocation count",b.source_compiler_invocations,2);eq("Original imported audit count",b.imported_type_audit_compiler_invocations,1);eq("Original admitted source count",ad.source_and_type_admissions.length,1);eq("Original rejected source count",ad.rejected_sources.length,1);eq("Original uninvoked count",b.uninvoked.length,4);
 for(const r of ct.entered_guard26){
   const consumed=J("entry_"+r.index+"_consumed"),started=J("entry_"+r.index+"_started"),original=pm.build_order[r.index];
   eq("Consumed exact marker "+r.index,r.marker,pin(I["entry_"+r.index+"_consumed"].pin));
   eq("Consumed exact source "+r.index,r.source,original.source);
   eq("Consumed exact target "+r.index,consumed.target,original);
   eq("Consumed preentry status "+r.index,consumed.status,"CONSUMED_BEFORE_PROCESS_ENTRY");
   eq("Consumed no reentry "+r.index,r.reentry_allowed,false);
   eq("Process source "+r.index,started.source,r.source);eq("Process module "+r.index,started.module,r.module);
   eq("Process entered once "+r.index,started.new_guard_source_compiler_invocations,1);ok("Process PID "+r.index,Number.isInteger(started.pid)&&started.pid>0);
 }
 for(const r of ct.guard26_uninvoked){
   const u=J("entry_"+r.index+"_uninvoked"),target=m.build_order[r.index-1];
   eq("Uninvoked receipt "+r.index,pin(I["entry_"+r.index+"_uninvoked"].pin),r.evidence.uninvoked);
   eq("Uninvoked original batch row "+r.index,u,b.uninvoked.find(x=>x.index===r.index));
   eq("Uninvoked identity remains fresh "+r.index,r.source,target.source);
   eq("Uninvoked original status "+r.index,u.status,"EXPLICIT_UNINVOKED");
   eq("Uninvoked zero invocation "+r.index,u.compiler_invocations,0);
   ok("Uninvoked actual blocker "+r.index,Array.isArray(u.blocked_imports)&&u.blocked_imports.length>0);
   ok("Uninvoked excluded nowhere "+r.index,!ct.excluded_source_ids.includes(r.source.git_blob));
 }
 eq("Metadata type counts",types.counts,{sources:7,source_bytes:108207,driver_bytes:39235,public_types:91,ordered_audits:44});
 eq("Type rows91",types.rows.length,91);eq("Type module rows7",types.modules.length,7);eq("Bundle rows7",bundle.rows.length,7);eq("Intake targets exact",intake.build_order,m.build_order);eq("Intake counts",intake.counts,types.counts);
 const refs={source_bundle:"source_bundle",public_types:"public_types",dependency_graph:"current_dependency_bindings",current_owner_qualification:"current_owner_qualification"};
 for(const [k,n]of Object.entries(refs))eq("Intake exact "+k,intake[k],pin(I[n].pin));
 eq("Manifest source IDs",a.source_ids,m.build_order.map(t=>t.source.git_blob));eq("Manifest new source IDs",a.new_guard_source_ids,a.source_ids);
 eq("Graph counts",g.counts,{providers:40,native:15,external:25,saved_git_providers:40,first_carrier_providers:0,selected:7,modules:47,missing:0,cycles:0,unnecessary:0});
 eq("Owner counts",own.counts,{prior_qualified:40,selected_uncompiled:7,whole_modules:47,additional_providers:0,affine_missing_carriers_required:0});
 const desc=J("prior_descriptor"),d25=J("adopted_guard25_descriptor"),d26=J("descriptor"),providers=desc.saved_git_providers.concat([d25.provider,d26.provider]);
 eq("Provider count40",providers.length,40);eq("Owner count47",own.current_owners.length,47);eq("Actual copied39",cache.restored_rows.length,39);
 const pfields=["module","source","object","imports","kind"],modules=new Map(),sdk=new Set(["Std","Lean"]);
 for(let n=0;n<providers.length;n++){
   const p=providers[n],row=g.providers[n],ow=own.current_owners[n],orig=n<39?cache.restored_rows[n]:ad.source_and_type_admissions[0];
   eq("Provider descriptor identity "+n,fields(row,pfields),fields(p,pfields));
   eq("Provider actual source/object "+n,fields(row,["module","source","object"]),fields(orig,["module","source","object"]));
   if(n<39){eq("Provider actual imports "+n,row.imports,orig.imports);eq("Provider actual original scope "+n,orig.original_qualification_scope_unchanged,true);eq("Provider actual no new type credit "+n,orig.new_full_public_type_credit,0);}
   eq("Owner provider identity "+n,fields(ow,pfields.concat("transport_kind")),fields(row,pfields.concat("transport_kind")));
   eq("Owner provider status "+n,ow.status,"QUALIFIED_ORIGINAL_SCOPE_COPIED_ONLY");eq("Owner provider no new credit "+n,ow.new_full_type_credit,0);
   eq("Owner original locator "+n,ow.qualification,{document:pin(I[n<39?"authority_cache":"authority_adoption"].pin),path:n<39?["restored_rows",n]:["source_and_type_admissions",0]});
   modules.set(row.module,row);
 }
 eq("Provider native15",g.providers.filter(r=>r.kind!=="ROOT361_ORIGINAL_NAMED_AUDITS").length,15);
 eq("Provider external25",g.providers.filter(r=>r.kind==="ROOT361_ORIGINAL_NAMED_AUDITS").length,25);
 eq("Provider bytes31143904",providers.reduce((s,r)=>s+r.object.bytes,0),31143904);
 eq("External original bytes9893336",g.providers.filter(r=>r.kind==="ROOT361_ORIGINAL_NAMED_AUDITS").reduce((s,r)=>s+r.object.bytes,0),9893336);
 eq("Saved38 catalogue exact",m.saved_carrier_catalog,pin(I.saved_carrier_catalog.pin));
 eq("Saved38 descriptor literal",m.prior_descriptor,pin(I.prior_descriptor.pin));
 eq("Added25 descriptor literal",m.adopted_guard25_descriptor,pin(I.adopted_guard25_descriptor.pin));
 eq("Added26 descriptor exact",m.adopted_guard26_descriptor,pin(I.descriptor.pin));
 const apiDocs={0:J("profile_current_api"),5:J("lineage_current_api"),6:J("mass_current_api")};
 const peerDocs={0:J("profile_repair_peer"),5:J("lineage_current_peer"),6:J("stockmass_closed_peer")};
 const apiNames={0:"profile_current_api",5:"lineage_current_api",6:"mass_current_api"},peerNames={0:"profile_repair_peer",5:"lineage_current_peer",6:"stockmass_closed_peer"};
 const chain=J("chain_type_api"),chainPeer=J("chain_type_peer");
 let srcBytes=0,drvBytes=0,fullTypes=0,audits=0;
 for(let n=0;n<7;n++){
   const target=m.build_order[n],br=bundle.rows[n],tm=types.modules[n],rows=types.rows.filter(r=>r.source_index===n),ow=own.current_owners[40+n],sg=g.selected[n];
   srcBytes+=target.source.bytes;drvBytes+=target.public_type_audit.source.bytes;fullTypes+=target.public_type_count;audits+=target.audits.length;
   eq("Target ordinal "+n,[target.index,target.new_subject_index],[n,n]);eq("Source text identity "+n,H.textPin(br.full_source),pin(target.source));eq("Driver text identity "+n,H.textPin(br.full_driver),pin(target.public_type_audit.source));
   eq("Bundle source target "+n,br.source,target.source);eq("Bundle driver target "+n,br.driver,target.public_type_audit);
   const imports=br.full_source.split("\n").filter(s=>s.startsWith("import ")).map(s=>s.slice(7).trim());
   eq("Source imports "+n,imports,target.imports);eq("Source options "+n,br.full_source.split("\n").filter(s=>s.startsWith("set_option ")),target.options);
   eq("Driver only imports subject "+n,br.full_driver.split("\n").filter(s=>s.startsWith("import ")),["import "+target.module]);
   ok("Source not previously entered "+n,!ct.excluded_source_ids.includes(target.source.git_blob));
   eq("Source admission remains pending "+n,target.status,"FRESH_NEW_SOURCE_UNCOMPILED");
   eq("Selected graph row "+n,sg,{index:n,module:target.module,source:target.source,imports:target.imports});
   eq("Selected owner identity "+n,fields(ow,["module","source","imports","author_api","independent_peer"]),fields(target,["module","source","imports","author_api","independent_peer"]));
   eq("Selected owner uncompiled "+n,ow.status,"SELECTED_SOURCE_ONLY_UNCOMPILED");eq("Selected owner no object "+n,ow.object,null);eq("Selected owner no native credit "+n,ow.new_native_credit,0);
   modules.set(target.module,sg);
   const srcAud=br.full_source.split("\n").filter(s=>s.startsWith("#print axioms ")).map(s=>s.slice(14));
   const drvAud=br.full_driver.split("\n").filter(s=>s.startsWith("#print axioms ")).map(s=>s.slice(14));
   eq("Source literal audit order "+n,srcAud,target.literal_ordered_audits);eq("Driver literal audit order "+n,drvAud,target.public_type_audit.literal_ordered_audits);
   eq("Qualified source audits "+n,srcAud.map(s=>s.startsWith(target.audit_namespace+".")?s:target.audit_namespace+"."+s),target.audits);
   eq("Qualified driver audits "+n,drvAud.map(s=>s.startsWith(target.audit_namespace+".")?s:target.audit_namespace+"."+s),target.public_type_audit.audits);
   eq("Source/driver same audits "+n,target.audits,target.public_type_audit.audits);eq("Module type count "+n,rows.length,target.public_type_count);
   eq("Driver exact example count "+n,(br.full_driver.match(/^example\b/gm)||[]).length,rows.length);
   eq("Module type authority "+n,fields(tm,["source_index","module","namespace","source","driver","api","type_api","public_type_count"]),{source_index:n,module:target.module,namespace:target.audit_namespace,source:target.source,driver:target.public_type_audit.source,api:target.author_api,type_api:target.driver_authority.api,public_type_count:target.public_type_count});
   eq("Module exact audit table "+n,[tm.source_literal_audits,tm.driver_literal_audits,tm.ordered_qualified_audits],[target.literal_ordered_audits,target.public_type_audit.literal_ordered_audits,target.audits]);
   const bypass=/\b(sorry|axiom|unsafe|implemented_by|native_decide|run_tac|IO\.Process)\b/g;
   eq("Source prohibited constructs absent "+n,br.full_source.match(bypass)||[],[]);eq("Driver prohibited constructs absent "+n,br.full_driver.match(bypass)||[],[]);
   if(n>=1&&n<=4){
     const old=flat(pm.build_order[n+1]);old.index=n;old.new_subject_index=n;
     eq("Literal closed26 target reused "+n,target,old);
     const oldRows=ptypes.rows.filter(r=>r.source_index===n+1).map(r=>({...r,source_index:n}));
     eq("Literal complete parent type rows reused "+n,rows,oldRows);
     const oldModule={...ptypes.modules[n+1],source_index:n};
     eq("Literal parent module table reused "+n,tm,oldModule);
   }else{
     const api=apiDocs[n],peer=peerDocs[n],sa=target.source_authority_binding,da=target.driver_authority;
     eq("Current full source API pin "+n,target.author_api,pin(I[apiNames[n]].pin));eq("Current source peer pin "+n,target.independent_peer,pin(I[peerNames[n]].pin));
     eq("Current source API binding "+n,pin(at(api,sa.api_source_path)),pin(target.source));eq("Current source peer binding "+n,pin(at(peer,sa.peer_source_path)),pin(target.source));eq("Current source peer status "+n,peer.status,sa.peer_status);
     eq("Whole own source API text "+n,api.whole_source_utf8,br.full_source);
     const ds=at(api,target.type_authority.declarations_path).filter(x=>target.type_authority.public_predicate==="NOT_PRIVATE"?!x.private:x.visibility==="public");
     eq("Public declaration count "+n,ds.length,rows.length);
     const dri=n===0?chain:api,drp=n===0?chainPeer:peer;
     eq("Driver API binding "+n,pin(at(dri,da.api_driver_path)),pin(target.public_type_audit.source));eq("Driver peer binding "+n,pin(at(drp,da.peer_driver_path)),pin(target.public_type_audit.source));eq("Driver peer closed status "+n,drp.status,da.peer_status);
     if(da.api_driver_text_path)eq("Whole own driver API text "+n,at(dri,da.api_driver_text_path),br.full_driver);
   }
   for(let j=0;j<rows.length;j++){
     const r=rows[j],label=n+":"+j;
     eq("Type ordinal "+label,r.type_index,j);eq("Type exact authority quartet "+label,[r.source,r.driver,r.api,r.type_api],[target.source,target.public_type_audit.source,target.author_api,target.driver_authority.api]);
     eq("Type module/namespace "+label,[r.module,r.namespace],[target.module,target.audit_namespace]);
     eq("Complete source header slice "+label,br.full_source.slice(r.source_header_start_utf16,r.source_header_end_utf16),r.complete_source_header);
     eq("Complete source header identity "+label,H.textPin(r.complete_source_header),r.source_header_identity);
     ok("Complete declaration in source "+label,br.full_source.includes(r.complete_source_declaration));
     eq("Complete imported example slice "+label,br.full_driver.slice(r.driver_example_start_utf16,r.driver_example_end_utf16),r.complete_imported_example);
     eq("Complete imported example identity "+label,H.textPin(r.complete_imported_example),r.imported_example_identity);
     if(apiDocs[n]){
       const api=apiDocs[n],d=at(api,r.source_declaration_path),typed=at(n===0?chain:api,r.type_contract_path);
       eq("Exact API declaration "+label,d[r.source_declaration_text_key],r.complete_source_declaration);
       eq("Exact API declaration name "+label,d[r.source_declaration_name_key],r.source_declaration_name);
       eq("Exact API full header "+label,typed[r.type_header_key],r.complete_source_header);eq("Exact API full type "+label,typed.full_type,r.complete_source_type);
       ok("Python eager default name present "+label,typeof typed.name==="string");
       const name=typed.qualified_name||typed.name,q=name.startsWith(target.audit_namespace+".")?name:target.audit_namespace+"."+name;
       eq("Qualified type name "+label,q,r.qualified_name);
       const example=typed.imported_example!==undefined?typed.imported_example:typed.full_example!==undefined?typed.full_example:"example :\n  ("+typed.full_type.replace(/\n/g,"\n   ")+") :=\n  @"+q;
       eq("Exact current example field "+label,example,r.complete_imported_example);
     }
   }
 }
 eq("Source byte total",srcBytes,108207);eq("Driver byte total",drvBytes,39235);eq("Full public types",fullTypes,91);eq("Audits44",audits,44);
 eq("Source bytes bundle",bundle.source_bytes,srcBytes);eq("Driver bytes bundle",bundle.driver_bytes,drvBytes);
 eq("Module uniqueness47",modules.size,47);eq("Module order complete",g.module_order,Array.from(modules.keys()));
 const active=new Set(),seen=new Set(),missing=[],cycles=[];
 function visit(n){if(sdk.has(n))return;if(active.has(n)){cycles.push(n);return;}if(seen.has(n))return;const x=modules.get(n);if(!x){missing.push(n);return;}active.add(n);for(const q of x.imports)visit(q);active.delete(n);seen.add(n);}
 for(const target of m.build_order)visit(target.module);
 eq("No missing project import",missing,[]);eq("No dependency cycle",cycles,[]);eq("Exact necessary closure",Array.from(seen).sort(),Array.from(modules.keys()).sort());
 const positions=new Map(g.module_order.map((s,i)=>[s,i]));
 for(const [name,row]of modules)for(const dep of row.imports)ok("Topological "+name+" -> "+dep,sdk.has(dep)||(positions.get(dep)<positions.get(name)));
 for(const [which,n]of [["lineage",5],["mass",6]]){
   const api=apiDocs[n],closure=api.complete_source_closure.modules,rows=own.cone_checks.filter(r=>r.subject===which);
   eq("Historical API retained "+which,own.historical_apis[which],pin(I[apiNames[n]].pin));eq("Complete historical cone count "+which,rows.length,closure.length);
   for(const r of rows){const old=closure.find(x=>x.module===r.module),cur=modules.get(r.module);
     ok("Historical cone owner present "+which+":"+r.module,!!old&&!!cur);
     eq("Historical source preserved "+which+":"+r.module,pin(r.historical_source),pin(old.source));
     eq("Current source bound "+which+":"+r.module,pin(r.current_source),pin(cur.source));
     eq("Current imports identical "+which+":"+r.module,old.imports,cur.imports);eq("Recorded import equality "+which+":"+r.module,r.imports_unchanged,true);
   }
 }
 const textByModule=new Map(bundle.rows.map(r=>[r.module,r.full_source]));
 textByModule.set("P196.CarrySwitchRunPairing",I.accepted_runpairing_source.raw);
 textByModule.set("P196.CarrySwitchRunControl",I.accepted_runcontrol_source.raw);
 for(let j=0;j<own.direct_contract_rebindings.length;j++){
   const r=own.direct_contract_rebindings[j],api=apiDocs[r.subject==="lineage"?5:6],old=api.direct_defining_contracts.contracts[r.index],src=textByModule.get(r.module),cur=modules.get(r.module);
   eq("Rebound original contract identity "+j,[r.module,r.name,pin(r.historical_source)],[old.module,old.name,pin(old.source)]);
   eq("Rebound original header "+j,r.old_header,old.full_header);eq("Rebound original declaration "+j,r.old_declaration,old.full_declaration);
   eq("Rebound current owner "+j,pin(r.current_source),pin(cur.source));
   ok("Rebound current whole declaration located "+j,typeof src==="string"&&src.includes(r.current_declaration));
   ok("Rebound current header located "+j,typeof src==="string"&&src.includes(r.current_header));
   eq("Rebound header equality flag "+j,r.header_unchanged,r.old_header===r.current_header);
   eq("Rebound declaration equality flag "+j,r.whole_declaration_unchanged,r.old_declaration===r.current_declaration);
 }
 const findings=checks.filter(c=>!c.pass);
 return {schema:"P196_GUARD27_INDEPENDENT_INTAKE_TYPE_OWNER_CHECKS_V1",comparisons:checks.length,checks,findings,execution:{source:0,provider:0,type_audit:0,controller:0,binary_fetch:0,original_endpoint:0},reuse:{closed26_peer:pin(I.parent_closed_peer.pin),four_targets:4,complete_literal_type_rows:46}};
}
