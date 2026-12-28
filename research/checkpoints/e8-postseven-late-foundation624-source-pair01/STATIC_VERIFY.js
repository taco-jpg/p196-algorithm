function verifySourcePair(I,G,H){
 const checks=[],eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 function C(name,pass,evidence={}){checks.push({name,pass:!!pass,evidence});if(!pass)throw Error(name);}
 function P(name,body,pin){C(name,eq(G.textPin(body),pin),{pin});}
 const post=I.post.json,late=I.late.json,dep=I.dependencies.json;
 const sources=new Map(I.sources.map(x=>[x.pin.git_blob,x]));
 function declaration(label,d,s){
  C(label+" full span",s.slice(d.start_utf16,d.end_utf16)===d.definition);
  C(label+" type span",s.slice(d.start_utf16,d.type_end_utf16)===d.header);
  P(label+" definition pin",d.definition,d.definition_pin);
  P(label+" type pin",d.header,d.header_pin);
 }
 for(const s of I.sources)P("Complete source "+s.pin.git_blob,s.text,s.pin);
 for(const [a,old]of [[post,I.oldPost.json],[late,I.oldLate.json]]){
  const s=sources.get(a.source.git_blob).text;
  for(const k of ["source","declarations","public_types","imports","options","printed_endpoints","private_aliases","inherited_aliases"])
   C(a.module+" unchanged "+k,eq(a[k],old[k]));
  C(a.module+" uncompiled",a.native_acceptance===false||(a.native_acceptance.compiled===false&&a.native_acceptance.new_accepted_modules===0));
  C(a.module+" literal imports",eq([...s.matchAll(/^import\s+([^\n]+)$/gm)].flatMap(x=>x[1].trim().split(/\s+/)),a.imports));
  C(a.module+" literal options",eq([...s.matchAll(/^set_option\s+.*$/gm)].map(x=>x[0]),a.options));
  C(a.module+" exact print order",eq([...s.matchAll(/^#print axioms\s+([A-Za-z0-9_.]+)$/gm)].map(x=>x[1].includes(".")?x[1]:a.namespace+"."+x[1]),a.printed_endpoints));
  C(a.module+" exactly two endpoints",a.public_types.length===2&&a.printed_endpoints.length===2&&new Set(a.printed_endpoints).size===2);
  for(const d of a.declarations)declaration(a.module+" own "+d.name,d,s);
  for(const d of a.public_types)C(a.module+" public duplication exact "+d.name,eq(d,a.declarations.find(x=>x.name===d.name)));
  for(const d of a.complete_supplier_declarations){
   const b=sources.get(d.source.git_blob);C(a.module+" full supplier source "+d.role+"/"+d.name,!!b&&eq(b.pin,d.source));
   declaration(a.module+" supplier "+d.role+"/"+d.name,d,b.text);
  }
  for(const x of a.supplier_source_files)C(a.module+" supplier file "+x.role,eq(sources.get(x.pin.git_blob)?.pin,x.pin));
  for(const x of a.private_aliases){
   C(a.module+" macro slice "+x.alias,s.slice(x.start_utf16,x.end_utf16)===x.text);
   P(a.module+" macro pin "+x.alias,x.text,x.text_pin);
   const d=x.supplier;declaration(a.module+" macro supplier "+x.alias,d,sources.get(d.source.git_blob).text);
  }
 }
 C("Own declarations13+15",post.declarations.length===13&&late.declarations.length===15);
 C("Supplier spans31+26",post.complete_supplier_declarations.length===31&&late.complete_supplier_declarations.length===26);
 C("Pair API exact current targets",eq(I.pairAPI.json.targets,[post,late]));
 C("Ordered two targets/four endpoints",eq(I.pairAPI.json.ordered_modules,[post.module,late.module])&&eq(I.pairAPI.json.endpoint_counts,[2,2])&&I.pairAPI.json.public_endpoint_count===4);
 C("All six projection macros unchanged",eq(post.projection_aliases,I.oldPost.json.projection_aliases)&&post.projection_aliases.length===6);
 for(const x of post.projection_aliases){
  C("Projection span "+x.field,I.postSource.text.slice(x.start_utf16,x.end_utf16)===x.text);
  P("Projection pin "+x.field,x.text,x.text_pin);
  C("Projection exact private name "+x.field,x.expected_qualified_projection==="_private."+x.supplier_module+".0."+x.supplier_structure.qualified_name+"."+x.field&&x.text.includes('.str "'+x.field+'"'));
  const count=I.postSource.text.split(x.alias+" tr").length-1;
  C("Projection application count "+x.field,count===x.occurrences,{count,expected:x.occurrences});
  declaration("Projection structure "+x.field,x.supplier_structure,sources.get(x.supplier_structure.source.git_blob).text);
 }
 C("No foreign private dot projections",!/\btr\.(high_bits|low|high|step|left_low|even_bulk)\b/.test(I.postSource.text));
 const ls=late.complete_supplier_declarations.at(-1),ps=post.public_types.find(x=>x.name===ls.name),os=I.oldLate.json.complete_supplier_declarations.at(-1);
 C("Current Post supplier source",eq(ls.source,post.source));
 C("Current Post supplier complete body/type",eq([ls.header,ls.definition],[ps.header,ps.definition]));
 C("Late imported theorem body/type unchanged",eq([ls.header,ls.definition],[os.header,os.definition]));
 for(let i=0;i<25;i++)C("Unchanged other Late supplier "+i,eq(late.complete_supplier_declarations[i],I.oldLate.json.complete_supplier_declarations[i]));
 const f=I.foundation.json,a=I.acceptance.json,m=I.master.json;
 C("Foundation accepted exact source/object/root",eq([f.root_acceptance,f.source,f.object],[I.acceptance.pin,a.source,a.object]));
 C("Foundation exact original source-binding record",eq(f.complete_original_source_binding,m.new_source_bindings[f.module]));
 C("Foundation full original target receipt",eq(f.complete_original_target_receipt,I.target.json)&&eq(I.target.json,m.targets[f.module]));
 C("Foundation physical source exact",eq(sources.get(f.source.git_blob)?.pin,f.source));
 C("Foundation accepted same source/object",I.target.json.source_sha256===f.source.sha256&&I.target.json.object_sha256===f.object.sha256&&I.target.json.strict_object_and_replayed_object_identical===true);
 C("Foundation input-only",f.current_role==="ACCEPTED_INPUT_ONLY"&&!f.selected_as_source_target&&f.proof_rebuilds===0&&f.proof_replays===0&&!I.pairAPI.json.ordered_modules.includes(f.module));
 C("No guessed Foundation runtime map record",f.runtime_map_record===null);
 C("Failed original master retained",m.status==="failed"&&f.original_master_status==="failed"&&eq(m.completed_targets,[f.module]));
 C("Historical source proposal classification preserved",f.complete_original_source_binding.classification==="NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE"&&f.preserved_historical_source_classification===true);
 C("Exact compiler/checker compatibility",eq(f.runtime,I.cropPlan.json.runtime));
 const records=dep.original_required_records;
 C("Original required101 unchanged",eq(records,I.required.json.records)&&eq(records,I.oldDependencies.json.original_required_records)&&Object.keys(records).length===101);
 C("Exact Crop623 parent",Object.keys(I.cropMap.json).length===623&&eq(dep.accepted_parent.map,I.cropMap.pin));
 C("No implicit input union",![f.module,post.module,late.module].some(n=>Object.hasOwn(I.cropMap.json,n))&&dep.no_input_union===true);
 for(const [n,r]of Object.entries(records)){
  C("Full original record "+n,eq(r,I.cropMap.json[n]));
  C("Original source/object identity "+n,/^[0-9a-f]{64}$/.test(r.source_sha256)&&/^[0-9a-f]{64}$/.test(r.object_sha256));
 }
 const graph=new Map(Object.entries(records).map(([n,r])=>[n,r.imports]));
 graph.set(f.module,f.complete_original_source_binding.imports);graph.set(post.module,post.imports);graph.set(late.module,late.imports);
 const active=new Set(),seen=new Set(),order=[];
 function visit(n){if(seen.has(n))return;if(active.has(n))throw Error("Cycle "+n);const im=graph.get(n);if(!im)throw Error("Missing import "+n);active.add(n);for(const x of im)if(x.startsWith("P196."))visit(x);active.delete(n);seen.add(n);order.push(n);}
 visit(post.module);visit(late.module);
 C("Independent complete104 topological closure",eq(order,dep.topological_order)&&order.length===104);
 C("102 accepted logical suppliers/two pending targets",dep.current_accepted_logical_suppliers===102&&dep.pending_targets===2&&dep.current_total===104);
 C("Exact direct chain",eq(post.imports,[f.module])&&eq(late.imports,[post.module]));
 C("Exact pending ancestors",eq(dep.future_targets.map(x=>x.pending_ancestors),[[],[post.module]]));
 for(let i=0;i<2;i++){const t=[post,late][i],r=dep.future_targets[i];C("Complete target dependency binding "+t.module,eq([r.source,r.complete_public_types,r.endpoints],[t.source,t.public_types,t.printed_endpoints]));C("Accepted ancestor list "+t.module,eq(r.accepted_dependencies,order.filter(x=>x!==post.module&&x!==late.module)));}
 C("All successor identities null",[I.scope.json,dep,I.pairAPI.json].every(x=>Object.values(x.actual_successor).every(v=>v===null)));
 C("No companions or runtime map",I.scope.json.companions_selected.length===0&&I.scope.json.runtime_map_created===false);
 for(const fam of I.inverse.json.families){
  const before=I.oldByPin[fam.before.git_blob],after=I.newByPin[fam.after.git_blob];
  function apply(input,forward){const out=JSON.parse(JSON.stringify(input));for(const c of forward?fam.changes:fam.changes.slice().reverse()){const from=forward?"old":"new",to=forward?"new":"old";let h=out;for(const k of c.path.slice(0,-1))h=h[k];const k=c.path.at(-1),exists=Object.hasOwn(h,k);C("Metadata "+fam.name+" "+(forward?"forward/":"reverse/")+c.path.join("/"),exists===c[from+"_exists"]&&(!exists||eq(h[k],c[from])));if(c[to+"_exists"])h[k]=JSON.parse(JSON.stringify(c[to]));else delete h[k];}return out;}
  const fw=JSON.stringify(apply(before.json,true),null,2)+"\n",rv=JSON.stringify(apply(after.json,false),null,2)+"\n";
  C("Exact forward UTF8 "+fam.name,fw===after.text);P("Forward full pin "+fam.name,fw,fam.after);
  C("Exact reverse UTF8 "+fam.name,rv===before.text);P("Reverse full pin "+fam.name,rv,fam.before);
 }
 C("Post source genuine reused",JSON.stringify(I.postReview.json).includes(I.postSource.pin.git_blob));
 C("Late original mathematical review reused",eq(I.lateReview.json.source,I.lateBaseline.pin));
 C("Exact normalized Late source review reused",JSON.stringify(I.normalizationReview.json.sources).includes(I.lateSource.pin.git_blob));
 return {schema:"p196.postseven-late.source-pair-static-checks.v1",status:"PASS_SOURCE_API_DEPENDENCIES_AND_METADATA_INVERSES_UNCOMPILED",checks,check_count:checks.length,source_changes:0,compiler_invocations:0,accepted_proof_replays:0,original_calls:0,new_runtime_map:null};
}
