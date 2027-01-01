function reviewObserver35(H,x){
 const checks=[],eq=(label,a,b)=>checks.push({label,ok:H.equal(a,b)}),ok=(label,v)=>checks.push({label,ok:!!v}),id=p=>p&&({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
 const {source,sourcePin,plan,planPin,inverse:iv,parentPeer,manifest,manifestPin,selectionPin,interfacePin,frozen,actual58,targets,apis,current960,harness}=x;
 eq("whole previous source",H.textPin(iv.before_utf8),id(iv.before));eq("whole current source",H.textPin(source),id(sourcePin));eq("exact after source",iv.after_utf8,source);
 eq("closed prior source",id(parentPeer.subject.source),id(iv.before));eq("closed prior plan",id(parentPeer.subject.plan),id(plan.parent_plan));ok("closed prior observer review",parentPeer.status.startsWith("CLOSED"));
 eq("immutable plan binding",id(iv.immutable_plan),id(planPin));eq("26 complete sequential regions",iv.regions.length,26);
 let f=iv.before_utf8;
 for(const [i,r]of iv.regions.entries()){eq("forward region"+i,f.slice(r.offset,r.offset+r.before.length),r.before);f=f.slice(0,r.offset)+r.after+f.slice(r.offset+r.before.length);}
 eq("whole forward source",f,source);
 for(const [i,r]of [...iv.regions.entries()].reverse()){eq("reverse region"+i,f.slice(r.offset,r.offset+r.after.length),r.after);f=f.slice(0,r.offset)+r.before+f.slice(r.offset+r.after.length);}
 eq("whole inverse source",f,iv.before_utf8);
 for(const n of ["controller","authority","workflow"])eq("frozen "+n,id(plan.frozen[n]),id(frozen[n]));
 eq("manifest",id(plan.manifest),id(manifestPin));eq("selection",id(plan.selection),id(selectionPin));eq("interface",id(plan.interface),id(interfacePin));eq("whole exact counts",plan.counts,manifest.counts);
 const names=["adopted_guard25","adopted_guard26","adopted_guard27","adopted_guard28","saved_affine","adopted_guard30","adopted_guard31","adopted_guard32","adopted_guard34"];
 const all=plan.providers.slice();eq("base prior omission providers",plan.providers.length,38);
 for(const k of names){const part=plan[k];ok("complete addition "+k,!!part);if(part)all.push(...(part.providers??[part.provider]));}
 eq("combined58 providers",all.length,58);eq("unique58 module owners",new Set(all.map(p=>p.module)).size,58);eq("exact total object bytes",all.reduce((n,p)=>n+p.object.bytes,0),38653904);
 const table=new Map(actual58.providers.map(p=>[p.module,p]));
 for(const p of all){const q=table.get(p.module);eq(p.module+" source",id(p.source),id(q?.source));eq(p.module+" object",id(p.object),id(q?.object));eq(p.module+" imports",p.imports,q?.imports);}
 eq("target order",plan.targets.map(t=>t.module),targets.map(t=>t.module));eq("19 fresh targets",plan.targets.length,19);
 for(const t of plan.targets){const q=targets[t.index];eq(t.module+" current module",t.module,q.module);eq(t.module+" current source",id(t.source),id(q.source));eq(t.module+" current driver",id(t.driver.source),id(q.driver));eq(t.module+" exact audit order",t.ordered_audits,q.ordered_audits);ok(t.module+" unconsumed",!current960.excluded_source_ids.includes(t.source.git_blob));}
 eq("strict uppercase adapter indices",plan.declaration_schema_adapters.map(a=>a.target_index),[0,16]);
 for(const a of plan.declaration_schema_adapters){const api=apis.find(p=>p.index===a.target_index).api;eq(a.module+" strict predicate",a.public_predicate,"VISIBILITY_PUBLIC_UPPERCASE");eq(a.module+" allowed schema",a.allowed_visibility,["PUBLIC","PRIVATE"]);ok(a.module+" no missing visibility",api.own_declarations.every(d=>a.allowed_visibility.includes(d.visibility)));const rows=api.own_declarations.filter(d=>d.visibility==="PUBLIC");eq(a.module+" all public declarations",rows.length,a.public_type_count);eq(a.module+" all names",rows.map(d=>d.qualified_name),a.public_names);eq(a.module+" full headers",rows.map(d=>d.full_header),a.all_public_headers);}
 const r=iv.regions[25],block=r.after.slice(0,r.after.indexOf("\n const savedRestored"));ok("synthetic harness includes exact whole new reader",harness.includes(block.trimEnd()));
 eq("added34 type credit",plan.adopted_guard34.original_public_types,12);eq("added34 audit credit",plan.adopted_guard34.original_ordered_audits,11);eq("added34 no fresh proof credit",plan.adopted_guard34.new_type_or_audit_credit,0);
 return {schema:"P196_ROOT_OBSERVER35_PRIMARY_REVIEW_CHECKS_V2",status:checks.every(c=>c.ok)?"CLOSED_PRIMARY_BINDINGS_NATIVE_RESULT_UNINVOKED":"FINDINGS",comparisons:checks.length,checks,findings:checks.filter(c=>!c.ok),actual35_invocations:0};
}