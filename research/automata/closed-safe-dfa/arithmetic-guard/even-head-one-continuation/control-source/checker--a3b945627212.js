// Independent static review only. No source, provider, imported driver or controller execution.

function checkEvenHeadRepairSource(M,H){
 const checks=[],t=(name,pass,detail)=>checks.push({name,pass:!!pass,...(!pass?{detail}: {})});
 const eq=(n,a,b)=>t(n,H.equal(a,b),{actual:a,expected:b}),pid=p=>p?{git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}:null,peq=(n,a,b)=>eq(n,pid(a),pid(b)),J=k=>JSON.parse(M[k].raw);
 const A=J("api"),B=J("old_api"),V=J("inverse"),E=J("evidence"),S=M.source.raw,old=M.old_source.raw,D=M.driver.raw;
 for(const [key,w]of Object.entries(M))if(w?.raw!==undefined&&w.pin){peq("immutable input "+key,H.textPin(w.raw),w.pin);t("whole input readback "+key,w.readback===true);}
 peq("fresh source exact",A.subject.source,M.source.pin);peq("old source exact",V.predecessor,M.old_source.pin);peq("new source exact",V.successor,M.source.pin);
 eq("full source API",A.source_text,S);eq("whole old inverse input",V.before_source,old);eq("whole new inverse output",V.after_source,S);eq("one measured source edit",V.operations.length,1);
 const o=V.operations[0];eq("exact before region",old.slice(o.before_start_utf16,o.before_start_utf16+o.before.length),o.before);eq("exact after region",S.slice(o.after_start_utf16,o.after_start_utf16+o.after.length),o.after);
 eq("whole forward source inverse",old.slice(0,o.before_start_utf16)+o.after+old.slice(o.before_start_utf16+o.before.length),S);
 eq("whole reverse source inverse",S.slice(0,o.after_start_utf16)+o.before+S.slice(o.after_start_utf16+o.after.length),old);
 eq("only explicit rewrite insertion",o.after,o.before.replace("  omega\n","  rw [Nat.mul_add, Nat.mul_one, Int.ofNat_add]\n  omega\n"));
 const declarations=s=>[...s.matchAll(/^(private[ \t]+)?(def|theorem)[ \t]+([A-Za-z_][\w']*)/gm)];
 const oldDecl=declarations(old),newDecl=declarations(S);
 eq("33 complete declarations",newDecl.length,33);eq("all declaration names unchanged",newDecl.map(x=>x[3]),oldDecl.map(x=>x[3]));
 eq("API all declaration names",A.own_declarations.map(x=>x.name),newDecl.map(x=>x[3]));
 for(let i=0;i<A.own_declarations.length;i++){
  const a=A.own_declarations[i],b=B.own_declarations[i];
  eq(a.name+" unchanged full header",a.header,b.header);eq(a.name+" unchanged complete result",a.result_type,b.result_type);eq(a.name+" unchanged binders",a.binders,b.binders);eq(a.name+" unchanged variable application",a.variables,b.variables);
  eq(a.name+" exact source offset",a.source_utf16_start,newDecl[i].index);t(a.name+" current full header slice",S.slice(a.source_utf16_start).startsWith(a.header));eq(a.name+" full header hash",H.sha256Text(a.header),a.header_sha256);
  if(a.name!=="signed_stock_update"){
   const oldEnd=i+1<oldDecl.length?oldDecl[i+1].index:old.indexOf("#print axioms",oldDecl[i].index);
   const newEnd=i+1<newDecl.length?newDecl[i+1].index:S.indexOf("#print axioms",newDecl[i].index);
   eq(a.name+" other declaration extent literal",S.slice(newDecl[i].index,newEnd),old.slice(oldDecl[i].index,oldEnd));
  }
 }
 const imports=s=>[...s.matchAll(/^import[ \t]+([^\r\n]+)/gm)].map(x=>x[1]);
 const options=s=>s.split("\n").filter(x=>x.startsWith("set_option "));
 eq("imports unchanged",imports(S),imports(old));eq("options unchanged",options(S),options(old));
 const audits=s=>[...s.matchAll(/^#print axioms\s+([^\r\n]+)/gm)].map(x=>x[1].trim()),mod=A.subject.module;
 eq("source audit order unchanged",audits(S),audits(old));eq("18 source audits",audits(S).length,18);eq("API full audit order",audits(S).map(x=>mod+"."+x),A.ordered_audits);
 eq("literal old driver retained",D,M.old_driver.raw);eq("full driver API",A.public_type_audit.source_text,D);peq("exact driver source",A.public_type_audit.source,M.driver.pin);
 eq("driver exact fully qualified audits",audits(D),A.ordered_audits);eq("24 public types",A.public_type_audit.public_type_count,24);
 const pub=A.own_declarations.filter(x=>!x.private),examples=[...D.matchAll(/^example\b[\s\S]*?(?=^example\b|^#print axioms|\nend\b)/gm)].map(x=>x[0].trim()),norm=s=>s.replace(/\s+/g," ").trim();
 eq("24 full public declarations",pub.length,24);eq("24 imported examples",examples.length,24);
 for(let i=0;i<pub.length;i++){const d=pub[i],s=examples[i],at=s.indexOf(":=");eq(d.name+" imported full type",norm(s.slice(0,at)),norm("example "+d.binders.join(" ")+" : "+d.result_type));eq(d.name+" exact imported application",norm(s.slice(at+2)),norm("@"+d.full_name+" "+d.variables.join(" ")));}
 t("fresh source has no proof escape",!/\b(sorry|admit|native_decide|unsafe|implemented_by)\b/.test(S.replace(/\/-[\s\S]*?-\//g,"")));
 eq("source reject original status",E.receipt_record.status,"REJECTED");eq("original failed exit",E.receipt_record.exit_code,1);eq("original source invoked once",E.receipt_record.original_invocations,1);eq("original provider invocations zero",E.receipt_record.dependency_cache_compiler_invocations,0);
 eq("original qualification remains rejected",E.qualification_record.status,"REJECTED");eq("original object unusable",E.qualification_record.usable_fresh_object,false);
 peq("exact original diagnostic",H.textPin(E.stdout_text),E.stdout);peq("diagnostic source",E.source,M.old_source.pin);
 t("measured arithmetic failure exactly identified",E.stdout_text.includes(":338:2: error: omega")&&E.stdout_text.includes("Int.ofNat (2 * (k + 1))")&&E.stdout_text.includes("Int.ofNat (2 * k)"));
 t("original failed axiom trace retained",E.stdout_text.includes("signed_stock_update' depends on axioms: [sorryAx]"));
 eq("fresh identity differs from consumed source",M.source.pin.git_blob===E.source.git_blob,false);
 t("official Int.ofNat_add identity",M.sdk.raw.includes("@[norm_cast] theorem ofNat_add (n m : Nat) : (↑(n + m) : Int) = n + m := rfl"));
 peq("official SDK hash bound",A.direct_defining_contracts.standard_int_lemma.source_identity,M.sdk.pin);
 for(const [k,v]of Object.entries(A.evaluation))eq("no author execution "+k,v,0);
 return checks;
}

function checkEvenHeadRepairAPI(M,H){
 const checks=[],t=(name,pass,detail)=>checks.push({name,pass:!!pass,...(!pass?{detail}: {})});
 const eq=(n,a,b)=>t(n,H.equal(a,b),{actual:a,expected:b}),pid=p=>p?{git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}:null,peq=(n,a,b)=>eq(n,pid(a),pid(b)),J=k=>JSON.parse(M[k].raw);
 const A=J("api"),B=J("old_api"),V=J("api_inverse"),O=J("overlay"),cache=J("cache"),adopt=J("adoption"),evidence=J("evidence"),inventory=J("inventory");
 const clone=x=>JSON.parse(JSON.stringify(x)),has=(o,k)=>Object.prototype.hasOwnProperty.call(o,k);
 const apply=(obj,op,reverse)=>{let p=obj;for(const k of op.path.slice(0,-1))p=p[k];const k=op.path[op.path.length-1],exists=reverse?op.before_exists:op.after_exists,value=reverse?op.before:op.after;if(exists)p[k]=clone(value);else delete p[k];};
 const at=(obj,path)=>{let p=obj;for(const k of path.slice(0,-1))p=p[k];const k=path[path.length-1];return {exists:has(p,k),value:p[k]};};
 peq("API inverse complete before pin",V.before,M.old_api.pin);peq("API inverse complete after pin",V.after,M.api.pin);eq("64 declared field operations",V.operations.length,64);
 const f=clone(B);for(let i=0;i<V.operations.length;i++){const o=V.operations[i],x=at(f,o.path);eq("API forward existence "+i,x.exists,o.before_exists);if(o.before_exists)eq("API forward old value "+i,x.value,o.before);apply(f,o,false);}
 eq("whole API forward structural equality",f,A);
 const r=clone(A);for(let i=V.operations.length-1;i>=0;i--){const o=V.operations[i],x=at(r,o.path);eq("API reverse existence "+i,x.exists,o.after_exists);if(o.after_exists)eq("API reverse current value "+i,x.value,o.after);apply(r,o,true);}
 eq("whole API reverse structural equality",r,B);
 peq("inherited closed header overlay",V.inherited_header_overlay,M.overlay.pin);
 const contracts=A.direct_defining_contracts.contracts;
 eq("36 complete direct defining contracts",contracts.length,36);
 eq("complete inherited type-level-let correction",contracts[O.correction.original_index],O.correction.current_contract);
 for(let i=0;i<contracts.length;i++)if(i!==O.correction.original_index)eq("unchanged direct contract "+i,contracts[i],B.direct_defining_contracts.contracts[i]);
 eq("no private provider calls",A.direct_defining_contracts.private_provider_calls,[]);
 const nodes=A.complete_source_closure.modules,oldNodes=B.complete_source_closure.modules,graph=A.complete_source_closure.graph,by=Object.fromEntries(nodes.map(n=>[n.module,n]));
 eq("32 complete source modules",nodes.length,32);eq("module order unchanged",nodes.map(n=>n.module),oldNodes.map(n=>n.module));eq("complete graph unchanged",graph,B.complete_source_closure.graph);eq("no unresolved graph imports",graph.missing,[]);
 const edges=[];for(const n of nodes){
  peq(n.module+" complete source identity",H.textPin(n.source_text),n.source);
  const im=[...n.source_text.matchAll(/^import[ \t]+([^\r\n]+)/gm)].flatMap(x=>x[1].trim().split(/\s+/));eq(n.module+" exact imports",im,n.imports);
  for(const target of im)if(target.startsWith("P196."))edges.push([n.module,target]);
  if(n.module===A.subject.module){peq("own fresh source node",n.source,M.source.pin);eq("own not admitted",n.object,null);eq("own native pending",n.status,"SOURCE_ONLY_MEASURED_REPAIR_UNCOMPILED");}
  else {const prior=oldNodes.find(x=>x.module===n.module),row=cache.restored_rows.find(x=>x.module===n.module)||adopt.accepted.find(x=>x.module===n.module);
   eq(n.module+" old complete source retained",n.source_text,prior.source_text);peq(n.module+" old source identity retained",n.source,prior.source);peq(n.module+" old object identity retained",n.object,prior.object);
   t(n.module+" current actual row present",!!row);peq(n.module+" actual source",row?.source,n.source);peq(n.module+" actual object",row?.object,n.object);eq(n.module+" complete current acceptance",n.current_acceptance,row);
  }
 }
 const sorted=a=>a.map(x=>JSON.stringify(x)).sort();eq("literal complete graph edges",sorted(graph.project_edges),sorted(edges));eq("43 project edges",edges.length,43);
 for(const d of contracts){const n=by[d.module];t(d.full_name+" supplier exists",!!n);peq(d.full_name+" exact supplier source",d.source,n.source);t(d.full_name+" full defining region literal",n.source_text.slice(d.source_utf16_start).startsWith(d.whole_declared_region));t(d.full_name+" complete header literal",d.whole_declared_region.startsWith(d.header));eq(d.full_name+" header hash",H.sha256Text(d.header),d.header_sha256);eq(d.full_name+" defining region hash",H.sha256Text(d.whole_declared_region),d.region_sha256);}
 peq("API actual cache",A.current_dependency_qualification.accepted_cache,M.cache.pin);peq("API Root adoption",A.current_dependency_qualification.root_adoption,M.adoption.pin);eq("31 actual suppliers",A.current_dependency_qualification.external_providers,31);
 const failed=adopt.failed.find(x=>x.module===A.subject.module);t("Root original failure present",!!failed);peq("Root failure original source",failed?.source,M.old_source.pin);peq("Root failure source receipt",failed?.receipt,evidence.receipt);peq("Root failure qualified receipt",failed?.qualified_receipt,evidence.qualification);peq("Root failure stdout",failed?.stdout,evidence.stdout);peq("Root failure consumed marker",failed?.consumed,evidence.consumed);
 eq("same original run",inventory.run_id,evidence.run_id);eq("same original job",inventory.job_id,evidence.job_id);eq("same original head",inventory.head,evidence.head);
 for(const [name,path,p]of [["stdout","source_2/STDOUT.txt",evidence.stdout],["receipt","source_2/RECEIPT.json",evidence.receipt],["qualification","source_2/QUALIFIED_RECEIPT.json",evidence.qualification],["consumed","source_2/SOURCE_CONSUMED.json",evidence.consumed]]){const row=inventory.files.find(x=>x.path===path);t("original inventory "+name,!!row);if(row)peq("exact original inventory "+name,row.pin,p);}
 t("fresh identity absent from accepted pool",cache.restored_rows.concat(adopt.accepted).every(x=>x.source.git_blob!==M.source.pin.git_blob));
 const map=J("map"),index=J("index");eq("11 author paths",map.entries.length,11);eq("unique author paths",new Set(map.entries.map(e=>e.path)).size,11);
 for(const e of map.entries){const w=M.map_readbacks[e.sha];t("whole delivery "+e.path,!!w&&w.readback);if(w)peq("exact delivery "+e.path,H.textPin(w.raw),{git_blob:e.sha,bytes:e.bytes,sha256:e.sha256});}
 peq("INDEX current source",index.source,M.source.pin);peq("INDEX complete API",index.full_api,M.api.pin);peq("INDEX driver",index.driver,M.driver.pin);peq("INDEX source inverse",index.source_inverse,M.inverse.pin);peq("INDEX API inverse",index.api_inverse,M.api_inverse.pin);
 return checks;
}

function reviewEvenHeadRepair(M,H){const source=checkEvenHeadRepairSource(M,H),api=checkEvenHeadRepairAPI(M,H),checks=source.concat(api);return{checks,comparisons:checks.length,findings:checks.filter(x=>!x.pass)};}
