function reviewContextSplit(x,H) {
const checks=[], add=(id,pass,detail)=>checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
const canon=v=>JSON.stringify(v,(_k,w)=>w&&typeof w==="object"&&!Array.isArray(w)?Object.fromEntries(Object.keys(w).sort().map(k=>[k,w[k]])):w), eq=(a,b)=>canon(a)===canon(b);
const pin=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
const occurrences=(s,t)=>t?s.split(t).length-1:0;
const equalBytes=(a,b)=>a.length===b.length&&a.every((v,i)=>v===b[i]);
const imports=t=>[...t.matchAll(/^import ([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
const prints=t=>[...t.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]);
const options=t=>t.split("\n").filter(l=>l.startsWith("set_option "));
const declNames=t=>[...t.matchAll(/^(?:(private)\s+)?(def|theorem|lemma|abbrev)\s+([A-Za-z_][A-Za-z0-9_]*)/gm)].map(m=>m[3]);
for(const [name,f] of Object.entries(x.files))add("file-pin:"+name,eq(H.pin(f.text),pin(f.pin)));
const d=x.files.delta.value,a=x.files.api.value,oldP=x.files.old_partition,oldC=x.files.old_context,data=x.files.data,part=x.files.partition,ctx=x.files.context;
for(const [field,file] of [["original_partition",oldP],["original_context",oldC],["data",data],["partition",part],["context",ctx]])add("delta-pin:"+field,eq(d[field],file.pin));
const move=d.moved_definitions;
add("moved-full-span",equalBytes(H.utf8(oldP.text).slice(move.old_start_byte,move.old_end_byte),H.utf8(move.text)));
add("moved-full-pin",eq(H.pin(move.text),pin(move.pin)));
add("moved-old-once",occurrences(oldP.text,move.text)===1);
add("moved-new-once",occurrences(data.text,move.text)===1);
add("partition-forward",d.partition_import_insertion.after+oldP.text.replace(move.text,"")===part.text);
add("partition-reverse",part.text.slice(d.partition_import_insertion.after.length).slice(0,move.old_start_byte)+move.text+part.text.slice(d.partition_import_insertion.after.length).slice(move.old_start_byte)===oldP.text);
add("partition-insertion-range",d.partition_import_insertion.old_start_byte===0&&d.partition_import_insertion.old_end_byte===0&&d.partition_import_insertion.before==="");
add("context-before-span",equalBytes(H.utf8(oldC.text).slice(d.context_import_replacement.old_start_byte,d.context_import_replacement.old_end_byte),H.utf8(d.context_import_replacement.before)));
add("context-forward",oldC.text.replace(d.context_import_replacement.before,d.context_import_replacement.after)===ctx.text);
add("context-reverse",ctx.text.replace(d.context_import_replacement.after,d.context_import_replacement.before)===oldC.text);
const ns="W20ScalarT240.Terminal22Selected16Phase53FourGuard";
const oldNamespacePrefix=oldP.text.slice(oldP.text.indexOf("namespace "),oldP.text.indexOf(move.text));
add("data-exact-source",data.text==="import Std\n\n"+oldNamespacePrefix+move.text+"end "+ns+"\n");
add("data-Std-only",eq(imports(data.text),["Std"]));
add("data-exact-two-public-defs",eq(declNames(data.text),["rejected53","retained53"])&&!/^private /m.test(data.text));
add("partition-no-old-definitions",!/^def (?:rejected53|retained53)\b/m.test(part.text));
add("data-no-new-prints",prints(data.text).length===0);
add("partition-ten-prints-unchanged",prints(part.text).length===10&&eq(prints(part.text),prints(oldP.text)));
add("context-six-prints-unchanged",prints(ctx.text).length===6&&eq(prints(ctx.text),prints(oldC.text)));
add("data-options-preserved",eq(options(data.text),options(oldP.text)));
add("partition-options-preserved",eq(options(part.text),options(oldP.text)));
add("context-options-preserved",eq(options(ctx.text),options(oldC.text)));
const currentSources=[data,part,ctx],sourceMap=new Map(Object.values(x.files).map(f=>[f.pin.git_blob,f]));
const oldOwn=[...x.files.old_partition_api.value.own.filter(r=>r.source.git_blob===oldP.pin.git_blob),...x.files.old_context_api.value.own];
add("own-count20",a.own.length===20&&oldOwn.length===20);
add("own-name-set",eq(a.own.map(r=>r.qualified_name).sort(),oldOwn.map(r=>r.qualified_name).sort()));
add("counts",eq(a.counts,{own:20,moved_public_definitions:2,partition_theorems:10,context_declarations:8,prints:16}));
for(const s of a.source_map){
 const file=sourceMap.get(s.pin.git_blob);
 add("source-map-identity:"+s.module,!!file&&eq(s.pin,file.pin));
 add("source-map-imports:"+s.module,eq(imports(file.text),s.imports));
 add("source-map-prints:"+s.module,eq(prints(file.text),s.prints));
 add("source-map-namespace:"+s.module,file.text.includes("namespace "+s.namespace+"\n")&&file.text.endsWith("end "+s.namespace+"\n"));
 add("source-map-declarations:"+s.module,eq(declNames(file.text),a.own.filter(r=>r.module===s.module).map(r=>r.name)));
}
for(const [kind,records] of [["own",a.own],["called",a.called]])for(const r of records){
 const file=sourceMap.get(r.source.git_blob);
 add(kind+"-source:"+r.qualified_name,!!file&&eq(r.source,file.pin));
 add(kind+"-span:"+r.qualified_name,!!file&&equalBytes(H.utf8(file.text).slice(r.start_byte,r.end_byte),H.utf8(r.full)));
 add(kind+"-assembly:"+r.qualified_name,r.type+r.separator+r.body===r.full);
 for(const k of ["full","type","body"])add(kind+"-"+k+"-pin:"+r.qualified_name,eq(H.pin(r[k]),pin(r[k+"_pin"])));
 if(kind==="own"){
   const old=oldOwn.find(q=>q.qualified_name===r.qualified_name);
   add("own-preserved-whole:"+r.qualified_name,old&&old.full===r.full&&old.type===r.type&&old.separator===r.separator&&old.body===r.body);
   add("own-preserved-name:"+r.qualified_name,old&&old.name===r.name&&old.qualified_name===r.qualified_name&&old.namespace===r.namespace&&old.kind===r.kind&&old.private===r.private);
   add("own-old-span:"+r.qualified_name,equalBytes(H.utf8(sourceMap.get(old.source.git_blob).text).slice(old.start_byte,old.end_byte),H.utf8(old.full)));
   add("own-module-map:"+r.qualified_name,r.module===(["rejected53","retained53"].includes(r.name)?"P196.W20ScalarT240.Terminal22Selected16Phase53FourGuardData":old.module));
   const sourceRecord=a.source_map.find(s=>s.module===r.module);
   add("own-path-map:"+r.qualified_name,r.source_file===sourceRecord.path);
 }else{
   const old=x.files.old_context_api.value.called.find(q=>q.qualified_name===r.qualified_name);
   add("called-full-preserved:"+r.qualified_name,old&&old.full===r.full&&old.type===r.type&&old.body===r.body&&old.separator===r.separator);
   add("called-metadata-map:"+r.qualified_name,r.name==="retained53"?eq(r,a.own.find(q=>q.name==="retained53")):eq(r,old));
 }
}
add("old-api-bindings",eq(a.inherited_exact_api.four_guard,x.files.old_partition_api.pin)&&eq(a.inherited_exact_api.initial_context,x.files.old_context_api.pin));
const currentDefs=a.own.filter(r=>r.kind==="def");
add("no-current-duplicate-public-names",new Set(a.own.map(r=>r.qualified_name)).size===20);
add("two-public-relocations",a.own.filter(r=>oldOwn.find(q=>q.qualified_name===r.qualified_name).module!==r.module).length===2);
const guard=x.files.guard2_restoration.value,carry=x.files.carry;
const dataModule=a.source_map[0].module,partModule=a.source_map[1].module,ctxModule=a.source_map[2].module,carryModule="P196.W20ScalarT240.Terminal22Selected16Phase53ActualCarryGuards";
add("carry-current-original-pin",eq(guard.subjects.find(s=>s.module===carryModule).source,carry.pin));
add("carry-header",eq(imports(carry.text),guard.imports[carryModule]));
add("context-direct-imports",eq(imports(ctx.text),[dataModule,carryModule]));
add("context-no-partition-import",!imports(ctx.text).includes(partModule));
add("partition-synchronized-data-import",imports(part.text)[0]===dataModule);
const graph=JSON.parse(JSON.stringify(guard.imports));
graph[dataModule]=imports(data.text);graph[ctxModule]=imports(ctx.text);
const ext=new Set(guard.external),closure=new Set(),missing=new Set();
function visit(m){if(ext.has(m)||closure.has(m))return;closure.add(m);if(!graph[m]){missing.add(m);return;}graph[m].forEach(visit);}
visit(ctxModule);
const originalNames=new Set(guard.foundation_bundle.selected.map(r=>r.module).concat(guard.original_objects.map(r=>r.module)));
const contextClosure=[...closure].sort(),contextNew=contextClosure.filter(m=>!originalNames.has(m));
add("context-complete-import-map",missing.size===0);
add("context-no-heavy-partition-cone",!closure.has(partModule)&&!closure.has("P196.W20ScalarT240.Terminal22Selected16Forced24HeadsPhase53Partition"));
add("context-only-three-source-records",eq(contextNew.sort(),[dataModule,ctxModule,carryModule].sort()));
add("context-only-retained-originals",contextClosure.filter(m=>!contextNew.includes(m)).every(m=>originalNames.has(m)));
guard.subjects.forEach(s=>visit(s.module));
add("proposed-four-subject-union",closure.size===29&&missing.size===0&&[...closure].filter(m=>!originalNames.has(m)).length===4&&[...closure].filter(m=>originalNames.has(m)).length===25);
const graphProjection={schema:"p196-phase53-import-split-independent-projection-v1",status:"SOURCE_ONLY_UNFROZEN_NOT_ACTIVATED",basis:x.files.guard2_restoration.pin,context_target:ctxModule,context_modules:contextClosure,context_subjects:contextNew,context_originals:contextClosure.filter(m=>originalNames.has(m)),proposed_four_targets:[...guard.subjects.map(s=>s.module),dataModule,ctxModule],proposed_four_modules:[...closure].sort(),imports:graph,external:guard.external,original_rows:[...guard.foundation_bundle.selected,...guard.original_objects],native_scope_mutated:false};
return {schema:"p196-phase53-import-split-independent-comparison-v1",status:checks.every(c=>c.pass)?"PASS":"FAIL",counts:{checks:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,own:20,called:10,moved:2,current_sources:3,prints:16,context_modules:contextClosure.length,context_current_sources:contextNew.length,context_originals:contextClosure.length-contextNew.length,proposed_four_modules:closure.size},failed:checks.filter(c=>!c.pass),checks,graphProjection,execution:{predicate_evaluations:0,numeric_queries:0,lean_invocations:0,native_actions:0,original_endpoint_calls:0,raw_object_actions:0,native_scope_changes:0}};
}