// Pure text/JSON verification only. No controller, helper, Lean, provider, or original endpoint execution.
const Guard14Hash = (() => {
function sha256Binary(s){const n=s.length,total=Math.ceil((n+9)/64)*64,byte=i=>i<n?s.charCodeAt(i):i===n?128:i>=total-8?Math.floor(n*8/2**(8*(total-1-i)))&255:0;const k=[],h=[];for(let p=2;k.length<64;p++){let q=true;for(let d=2;d*d<=p;d++)if(p%d===0){q=false;break;}if(q){if(h.length<8)h.push((Math.sqrt(p)%1*4294967296)|0);k.push((Math.cbrt(p)%1*4294967296)|0);}}const R=(x,n)=>(x>>>n)|(x<<(32-n)),w=[];for(let o=0;o<total;o+=64){for(let j=0;j<16;j++)w[j]=(byte(o+4*j)<<24)|(byte(o+4*j+1)<<16)|(byte(o+4*j+2)<<8)|byte(o+4*j+3);for(let j=16;j<64;j++){const x=w[j-15],y=w[j-2];w[j]=(w[j-16]+(R(x,7)^R(x,18)^(x>>>3))+w[j-7]+(R(y,17)^R(y,19)^(y>>>10)))|0;}let[A,B,C,D,E,F,G,H]=h;for(let j=0;j<64;j++){const u=(H+(R(E,6)^R(E,11)^R(E,25))+((E&F)^(~E&G))+k[j]+w[j])|0,v=((R(A,2)^R(A,13)^R(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+u)|0;D=C;C=B;B=A;A=(u+v)|0;}for(const[j,v]of[A,B,C,D,E,F,G,H].entries())h[j]=(h[j]+v)|0;}return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1Binary(s){const n=s.length,total=Math.ceil((n+9)/64)*64,w=new Int32Array(80),rot=(x,k)=>(x<<k)|(x>>>(32-k));let h0=0x67452301,h1=0xefcdab89|0,h2=0x98badcfe|0,h3=0x10325476,h4=0xc3d2e1f0|0;const byte=i=>i<n?s.charCodeAt(i):i===n?128:i>=total-8?Math.floor(n*8/2**(8*(total-1-i)))&255:0;for(let o=0;o<total;o+=64){for(let j=0;j<16;j++){const q=o+4*j;w[j]=(byte(q)<<24)|(byte(q+1)<<16)|(byte(q+2)<<8)|byte(q+3);}for(let j=16;j<80;j++)w[j]=rot(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let a=h0,b=h1,c=h2,d=h3,e=h4;for(let j=0;j<80;j++){const f=j<20?(b&c)|(~b&d):j<40?b^c^d:j<60?(b&c)|(b&d)|(c&d):b^c^d,k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6,t=(rot(a,5)+f+e+k+w[j])|0;e=d;d=c;c=rot(b,30);b=a;a=t;}h0=(h0+a)|0;h1=(h1+b)|0;h2=(h2+c)|0;h3=(h3+d)|0;h4=(h4+e)|0;}return[h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function textPin(raw){const b=unescape(encodeURIComponent(raw));return{git_blob:sha1Binary("blob "+b.length+"\0"+b),bytes:b.length,sha256:sha256Binary(b)};}
function equal(a,b){if(a===b)return true;if(a===null||b===null||typeof a!=="object"||typeof b!=="object")return false;if(Array.isArray(a)!==Array.isArray(b))return false;const ka=Object.keys(a).sort(),kb=Object.keys(b).sort();return ka.length===kb.length&&ka.every((k,i)=>k===kb[i]&&equal(a[k],b[k]));}

function sha256Text(raw){return sha256Binary(unescape(encodeURIComponent(raw)));}

return {textPin,equal};
})();
function checkGuard14(I) {
const H=Guard14Hash;

const out=[],c=(name,pass)=>out.push({name,pass:!!pass}),eq=H.equal,pin=H.textPin,phys=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256}),T=p=>I.raw[p.git_blob],J=p=>JSON.parse(T(p)),at=(o,p)=>p.reduce((x,k)=>x[k],o);
const m=J(I.pins.manifest),s=J(I.pins.selection),a=J(I.pins.authority),inter=J(I.pins.interface),v=J(I.pins.inverse),bundle=J(m.source_bundle),types=J(m.public_types),graph=J(m.current_dependency_bindings),overlay=J(m.current_parent_selection_overlay),r13=J(m.guard13_restoration),prior=J(r13.original_manifest),batch13=J(r13.batch),cache13=J(r13.cache);
const source=T(I.pins.controller),old=v.before_source,extract=raw=>{const lines=raw.split("\n"),out={};for(let i=0;i<lines.length;i++){const hit=/^(def|class)\s+(\w+)\b/.exec(lines[i]);if(!hit)continue;let j=i+1;while(j<lines.length&&(lines[j].trim()===""||/^\s/.test(lines[j])))j++;out[hit[2]]=lines.slice(i,j).join("\n").trimEnd();}return out;},before=extract(old),after=extract(source);
for(const q of Object.values(I.pins))c("current full text identity "+q.git_blob,eq(pin(T(q)),phys(q)));
c("executed parent identity",v.before.git_blob==="5b957c8c377bcb463ac032266a21d9e284a4173d"&&eq(pin(old),v.before));c("current entire source identity",source===v.after_source&&eq(pin(source),v.after));c("four whole controller edits",v.operations.length===4);
const invert=(tag,z)=>{let f=z.before_source,r=z.after_source;for(const[i,x]of z.operations.entries()){c(tag+" forward slice "+i,f.slice(x.before_start_utf16,x.before_start_utf16+x.before.length)===x.before);f=f.slice(0,x.before_start_utf16)+x.after+f.slice(x.before_start_utf16+x.before.length);}for(let i=z.operations.length-1;i>=0;i--){const x=z.operations[i];c(tag+" reverse slice "+i,r.slice(x.after_start_utf16,x.after_start_utf16+x.after.length)===x.after);r=r.slice(0,x.after_start_utf16)+x.before+r.slice(x.after_start_utf16+x.after.length);}c(tag+" whole forward",f===z.after_source);c(tag+" whole reverse",r===z.before_source);};
invert("controller",v);for(const[k,n]of [["activation","activation_guard"],["validation","validate_inputs"],["main","main"]]){const z=v.components[k];invert(k,z);c(k+" entire current function",z.after_source.trimEnd()===after[n]);c(k+" entire old function",z.before_source.trimEnd()===before[n]);}
c("only three existing functions change",eq(Object.keys(before).filter(k=>before[k]!==after[k]),["activation_guard","validate_inputs","main"]));c("only one added function",eq(Object.keys(after).filter(k=>!before[k]),["restore_original_guard13_passes"]));
c("32 inherited functions",v.unchanged_functions.length===32);for(const x of v.unchanged_functions){c("literal inherited function "+x.name,before[x.name]===after[x.name]);c("inherited whole body identity "+x.name,eq(pin(x.name==="emit_cloud_files"?source.slice(source.indexOf("def emit_cloud_files("),source.indexOf("\ndef api_json(")).trimEnd()+"\n":after[x.name]+"\n"),x.source));}
c("literal SafeRedirect",before.SafeRedirect===after.SafeRedirect);c("literal failure boundary",old.slice(old.lastIndexOf('\nif __name__'))===source.slice(source.lastIndexOf('\nif __name__')));
c("closed new helper body",eq(pin(after.restore_original_guard13_passes+"\n"),I.helper));c("helper descriptor exact",eq(m.guard13_restoration,I.helper_descriptor));c("helper component identity",eq(v.components.new_restorer,I.helper));
const constJson=(raw,name)=>JSON.parse(raw.match(new RegExp("^"+name+"=(.+)$","m"))[1]);
c("current manifest constant",eq(constJson(source,"MANIFEST_PIN"),I.pins.manifest));c("current authority constant",eq(constJson(source,"AUTHORITY_PIN"),I.pins.authority));c("disabled current body",constJson(source,"PLAN_STATUS")==="DISABLED_AWAITING_ROOT_FREEZE");
c("activation only generation filename",after.activation_guard===before.activation_guard.replace("original-guard13-ACTIVATE.json","original-guard14-ACTIVATE.json"));
const commonKeys=["selection","counts","historical_dependency_authority","current_consumption_context","restoration","guard2_restoration","guard3_restoration","guard4_restoration","guard5_quarantine","guard6_restoration","guard7_restoration","guard8_restoration","guard8_quarantine","guard9_restoration","historical_guard9_quarantined_public_type_audit","current_dependency_bindings","source_reviews","historical_guard10_computational_probe","current_parent_selection_overlay","guard10_restoration","guard11_restoration","guard12_restoration","guard13_restoration"];
for(const k of commonKeys)c("complete authority field "+k,eq(a[k],m[k]));
for(const k of ["build_order","counts","limits","restoration","guard2_restoration","guard3_restoration","guard4_restoration","guard5_quarantine","guard6_restoration","guard7_restoration","guard8_restoration","guard8_quarantine","guard9_restoration","historical_guard9_quarantined_public_type_audit","current_dependency_bindings","source_bundle","public_types","source_reviews","current_parent_selection_overlay","guard10_restoration","guard11_restoration","guard12_restoration","guard13_restoration"])c("complete selection field "+k,eq(s[k],m[k]));
c("manifest schema",m.schema==="P196_ORIGINAL_GUARD14_NATIVE_MANIFEST_V1");c("selection schema",s.schema==="P196_ORIGINAL_GUARD14_EXACT_SELECTION_V1");c("task across controls",m.task===a.task&&a.task==="root494839-original-guard14"&&s.task===a.task);
c("native scope exact",m.result_scope===a.result_scope&&m.result_scope==="ACTUAL_LEAN_SOURCE_COMPILATION_ORDERED_AXIOMS_AND_IMPORTED_TYPES");
c("unchanged runtime and limits",eq(m.runtime,prior.runtime)&&eq(m.limits,prior.limits)&&eq(m.limits,a.limits)&&eq(m.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1}));
c("authority disabled",a.status==="DISABLED_AWAITING_ROOT_FREEZE"&&a.execution_authorized===false);
for(const k of ["restored_provider_compiler_invocations","historical_objects_copied","historical_registry_or_ledger_writes","prior_imported_type_audit_reexecutions","quarantined_original_objects_copied","quarantined_proof_source_recompilations","quarantined_imported_type_audit_invocations_max"])c("authority zero "+k,a[k]===0);
c("authority no retries or checker",a.automatic_retry_allowed===false&&a.separate_official_object_checker===false&&a.dependency_cache_rebuild_authorized===false);
c("one source entry per identity",a.source_invocations_per_identity_in_this_run===1&&a.prior_fresh_objects_copied===45&&eq(a.dependency_cache_source_ids,[]));
c("closed source peer field",a.source_reviews.all_selected_source_peers_closed===true);

const targets=m.build_order,expected=I.expected_subjects,ids=targets.map(t=>t.source.git_blob),path=x=>x.split(".").join("/")+".lean";
c("nine exact source identities",eq(ids,expected.map(x=>x.source.git_blob))&&targets.length===9&&new Set(ids).size===9&&new Set(targets.map(x=>x.module)).size===9);
c("authority source order",eq(ids,a.source_ids)&&eq(ids,a.new_guard_source_ids));
c("exact totals",targets.reduce((n,t)=>n+t.source.bytes,0)===72466&&targets.reduce((n,t)=>n+t.audits.length,0)===62);
c("whole bundle schema",bundle.schema==="P196_ORIGINAL_GUARD14_COMPLETE_SOURCE_BUNDLE_V1"&&bundle.rows.length===9&&bundle.source_byte_total===72466);
c("type packet schema/counts",types.schema==="P196_ORIGINAL_GUARD14_PUBLIC_TYPE_CONTRACTS_V1"&&eq(types.counts,{current_public_types:73,prior_passed_public_types:394,prior_passed_type_reexecutions:0,current_drivers:9,prior_guard13_passed_types:35}));
c("nine complete driver records",m.new_source_public_type_audits.length===9&&eq(m.new_source_public_type_audits,types.drivers));
c("complete driver-by-module map",eq(m.public_type_audits_by_module,Object.fromEntries(targets.map((t,i)=>[t.module,m.new_source_public_type_audits[i]]))));
for(const [i,t]of targets.entries()){
 const n="subject "+i+" ",e=expected[i],row=bundle.rows[i],driver=m.new_source_public_type_audits[i],tm=types.new_modules[i],api=J(t.author_api),peer=J(t.independent_peer),binding=t.source_authority_binding,src=row.full_source,dt=e.driver_text;
 c(n+"whole source dictionary",eq(t.source,e.source));c(n+"full source bytes",src===e.source_text&&eq(pin(src),phys(t.source)));c(n+"whole source bundle row",row.module===t.module&&eq(row.source,t.source)&&row.role===t.role);
 c(n+"position and path",t.index===i&&t.new_subject_index===i&&t.role==="new_guard_source"&&t.relative_source===path(t.module)&&t.module===e.module);
 c(n+"literal imports",eq(t.imports,e.imports)&&eq(Array.from(src.matchAll(/^import\s+(\S+)\s*$/gm),x=>x[1]),t.imports));
 c(n+"literal options",eq(Array.from(src.matchAll(/^set_option .+$/gm),x=>x[0]),t.options));
 c(n+"literal source audit labels",eq(Array.from(src.matchAll(/^#print axioms .+$/gm),x=>x[0]),t.literal_ordered_audits));
 c(n+"expected full audit names",eq(t.audits,e.audits));c(n+"source no bypass",!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b/m.test(src));
 c(n+"whole API and peer source path",eq(at(api,binding.api_source_path),t.source)&&eq(at(peer,binding.peer_source_path),t.source));c(n+"closed peer status",peer.status===binding.peer_status);
 c(n+"exact source review dictionary",eq(m.source_reviews.subjects[i],{module:t.module,source:t.source,author_api:t.author_api,independent_peer:t.independent_peer,source_authority_binding:binding}));
 const db=t.driver_authority,dp=J(db.independent_peer);c(n+"distinct driver peer source",eq(at(dp,db.peer_driver_path),driver.source)&&dp.status===db.peer_status);
 c(n+"exact descriptor target",eq(driver,t.public_type_audit)&&eq(driver.audits,t.audits)&&driver.public_type_count===e.public_type_count);
 c(n+"exact driver bytes",eq(driver.source,e.driver)&&eq(pin(dt),phys(driver.source)));
 c(n+"literal driver commands",eq(Array.from(dt.matchAll(/^#print axioms .+$/gm),x=>x[0]),driver.literal_ordered_audits));
 const local=Array.from(dt.matchAll(/^#print axioms\s+(.+)$/gm),x=>x[1]),ns=Array.from(dt.matchAll(/^namespace\s+(\S+)/gm),x=>x[1]).at(-1),full=local.map(x=>x.startsWith(t.module+".")?x:(ns||t.module)+"."+x);
 c(n+"local labels resolve to full emitted names",eq(full,driver.audits)&&local.length===driver.audits.length);
 c(n+"public examples exact count",Array.from(dt.matchAll(/^example\b/gm)).length===driver.public_type_count&&driver.public_type_count===tm.rows.length);
 c(n+"driver no bypass",!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b/m.test(dt));
 c(n+"type module identity",tm.module===t.module&&eq(tm.source,t.source));
 const own=api.own_declarations;
 for(const [j,q]of tm.rows.entries()){
  const label=n+"type "+j+" ",decl=q.author_declaration;
  c(label+"complete author declaration",own.some(x=>eq(x,decl)));
  c(label+"full header and type",q.complete_type_header===(decl.full_header??decl.header)&&q.full_type===(decl.full_type??null));
  c(label+"qualified name",q.name===(decl.qualified_name||decl.name)&&q.module===t.module&&q.kind===decl.kind);
  c(label+"whole current declaration",src.slice(decl.source_start_utf16,decl.source_end_utf16).trimEnd()===(decl.full_declaration??decl.complete_declaration).trimEnd());
  c(label+"complete current example",dt.includes(q.example.trimEnd())&&q.example.trimStart().startsWith("example"));
  c(label+"declared explicit type representation",q.full_type_representation==="EXPLICIT_COMPLETE_TYPE"||q.full_type_representation==="COMPLETE_AUTHOR_HEADER_AND_DRIVER_EXAMPLE");
 }
 if(i===0){
  c(n+"fresh measured status",t.status==="FRESH_MEASURED_REPAIR_UNCOMPILED"&&t.partition==="measured_original_guard13_repair");
  c(n+"failed original binding",eq(t.original_guard13,{index:0,source:prior.build_order[0].source,manifest:r13.original_manifest,batch:r13.batch,disposition:"REJECTED",proof_reentry_allowed:false}));
  c(n+"fresh source and unchanged driver",t.source.git_blob!==prior.build_order[0].source.git_blob&&t.measured_repair.public_type_driver_unchanged===true&&eq(driver.source,prior.build_order[0].public_type_audit.source));
 }else if(i===1||i===2){
  const old=prior.build_order[i],u=batch13.uninvoked[i-1];
  c(n+"original untouched status",t.status==="ORIGINAL_GUARD13_EXPLICIT_UNINVOKED"&&t.partition==="unchanged_original_guard13_uninvoked");
  c(n+"exact old uninvoked source",t.module===old.module&&t.module===u.module&&eq(t.source,old.source)&&eq(t.source,u.source));
  for(const k of ["imports","options","literal_ordered_audits","audits"])c(n+"retained "+k,eq(t[k],old[k]));
  for(const[k,val]of Object.entries(old.public_type_audit))c(n+"old driver field "+k,eq(driver[k],val));
 }else c(n+"new source-only status",t.status==="FRESH_NEW_SOURCE_UNCOMPILED"&&t.partition==="new_original_target_source");
 c(n+"theorem evidence only",t.evidence_kind==="LEAN_THEOREM_AND_DEFINITION_SOURCE");
}
c("73 complete type rows",types.new_modules.reduce((n,x)=>n+x.rows.length,0)===73);

const restoreKeys=["restoration","guard2_restoration","guard3_restoration","guard4_restoration","guard6_restoration","guard7_restoration","guard8_restoration","guard9_restoration","guard10_restoration","guard11_restoration","guard12_restoration","guard13_restoration"];
const historicalKeys=["restoration","guard2_restoration","guard3_restoration","guard4_restoration","guard5_quarantine","guard6_restoration","guard7_restoration","guard8_restoration","guard9_restoration","guard10_restoration","guard11_restoration","guard12_restoration","guard13_restoration"];
const descriptors=Object.fromEntries(historicalKeys.map(k=>[k,J(m[k])])),providers=restoreKeys.flatMap(k=>descriptors[k].rows),batches=historicalKeys.map(k=>J(descriptors[k].batch)),entered=new Set(batches.flatMap(b=>b.results.map(r=>r.source.git_blob))),ledger=J(m.current_consumption_context),oldTypes=J(prior.public_types);
c("prior43 retained exact provider rows",eq(providers.slice(0,43).map(x=>({module:x.module,source:x.source,object:x.object})),cache13.restored_rows.map(x=>({module:x.module,source:x.source,object:x.object}))));
c("two actual Guard13 rows only",eq(providers.slice(-2),r13.rows));c("45 distinct copied provider modules",providers.length===45&&new Set(providers.map(x=>x.module)).size===45);
c("38984712 copied bytes",providers.reduce((n,x)=>n+x.object.bytes,0)===38984712);
c("graph provider identity order",eq(graph.providers.map(x=>({module:x.module,source:x.source,object:x.object})),providers.map(x=>({module:x.module,source:x.source,object:x.object}))));
c("graph selected entire identities",eq(graph.selected,targets.map(t=>({index:t.index,module:t.module,source:t.source,imports:t.imports,role:t.role,partition:t.partition,evidence_kind:t.evidence_kind}))));
c("graph exact counts",eq(graph.counts,{providers:45,selected:9,modules:54,selected_import_edges:12,missing:0,cycles:0}));
c("no graph quarantine",eq(graph.quarantined,[]));
const seen=new Map(providers.map(x=>[x.module,{kind:"ACTUAL_QUALIFIED_PROVIDER",source:x.source,object:x.object}])),edges=[];
for(const t of targets){for(const name of t.imports){const p=seen.get(name);c("resolved current import "+t.module+" -> "+name,!!p);if(p)edges.push({from:t.module,to:name,...p});}c("no provider shadow "+t.module,!seen.has(t.module));seen.set(t.module,{kind:"EARLIER_SELECTED_NEW_SOURCE",source:t.source,index:t.index});}
c("exact reconstructed12 graph edges",eq(edges,graph.selected_import_edges));c("same earlier selected dependencies",eq(overlay.current_selected_dependencies,edges.filter(x=>x.kind==="EARLIER_SELECTED_NEW_SOURCE")));
c("803 earlier unique consumed identities",ledger.count===803&&ledger.consumed_source_ids.length===803&&new Set(ledger.consumed_source_ids).size===803);
for(const t of targets){c("not entered in original guard batches "+t.index,!entered.has(t.source.git_blob));c("not in historical803 consumption "+t.index,!ledger.consumed_source_ids.includes(t.source.git_blob));c("not copied provider identity "+t.index,!providers.some(x=>x.source.git_blob===t.source.git_blob));}
for(const[k,p]of Object.entries(r13.prior_restorations))c("same inherited restoration input "+k,eq(prior[k],m[k])&&eq(m[k],p));
for(const k of Object.keys(prior).filter(k=>k==="historical_dependency_authority"||k==="current_consumption_context"||k==="historical_guard10_computational_probe"||k==="prior_core_public_type_audit"||/^prior_guard\d+_public_type_audits$/.test(k)))c("literal historical manifest evidence "+k,eq(prior[k],m[k]));
c("old current parent overlay retained historically",eq(m.historical_guard13_parent_selection_overlay,prior.current_parent_selection_overlay));
for(const k of Object.keys(oldTypes).filter(k=>k==="core"||/^prior_guard\d+_passed_modules$/.test(k)))c("literal retained whole type-contract block "+k,eq(oldTypes[k],types[k]));
c("Guard13 two passed type contract blocks",eq(types.prior_guard13_passed_modules,[oldTypes.new_modules[3],oldTypes.new_modules[4]]));
c("Guard13 passed receipts exact",eq(m.prior_guard13_public_type_audits.map(x=>x.receipt),batch13.imported_type_audit_results));
const totalPrior=types.core.rows.length+Object.keys(types).filter(k=>/^prior_guard\d+_passed_modules$/.test(k)).reduce((n,k)=>n+types[k].reduce((a,x)=>a+x.rows.length,0),0);
c("394 exact prior complete types",totalPrior===394&&m.counts.prior_imported_public_types===totalPrior);
c("35 new copied prior types",m.counts.prior_guard13_public_types===35&&r13.rows.reduce((n,x)=>n+x.imported_public_type_count,0)===35);
c("430 retained source audits",m.counts.restored_original_ordered_axioms===prior.counts.restored_original_ordered_axioms+r13.rows.reduce((n,x)=>n+x.source_audit_count,0)&&m.counts.restored_original_ordered_axioms===430);
c("current source/type/process count agreement",m.counts.new_guard_sources===9&&m.counts.source_processes_max===9&&m.counts.source_bytes===72466&&m.counts.new_guard_ordered_axioms===62&&m.counts.total_source_ordered_axioms===62&&m.counts.imported_type_audits_max===9&&m.counts.new_public_types===73);
c("current pool count agreement",m.counts.restored_fresh_objects===45&&m.counts.restored_object_bytes===38984712);
for(const k of ["dependency_cache_sources","dependency_ordered_axioms","quarantined_original_objects","quarantined_object_bytes","quarantined_imported_type_audits_max","quarantined_public_types","quarantined_ordered_audits","quarantined_proof_source_recompilations","core_public_types","bounded_computational_sources","bounded_computational_eval_commands"])c("zero current count "+k,m.counts[k]===0);
c("overlay status",overlay.status==="CURRENT_SELECTION_BINDINGS_NOT_NATIVE_ACCEPTANCE");
for(const[k,other]of [["original_guard13_manifest","original_manifest"],["original_guard13_batch","batch"],["original_guard13_cache","cache"],["root_custody_review","root_custody_review"],["root_accepted_two","root_acceptance"]])c("overlay original authority "+k,eq(overlay[k],r13[other]));
c("overlay exact selected APIs",eq(overlay.selected_subjects,targets.map(t=>({module:t.module,source:t.source,author_api:t.author_api}))));
c("overlay two current qualified suppliers",eq(overlay.current_qualified_parents,graph.providers.slice(-2)));
c("overlay rejected and uninvoked retained",eq(overlay.original_failed,r13.original_failed)&&eq(overlay.original_uninvoked,batch13.uninvoked));
c("overlay measured contract identity",eq(overlay.measured_monitor_contract_continuity.original_source,prior.build_order[0].source)&&eq(overlay.measured_monitor_contract_continuity.current_source,targets[0].source)&&eq(overlay.measured_monitor_contract_continuity.current_api,targets[0].author_api)&&eq(overlay.measured_monitor_contract_continuity.distinct_peer,targets[0].independent_peer));
c("overlay no source change or execution",overlay.source_changes===0&&overlay.source_execution===0&&overlay.provider_replay===0);
const main=after.main,oldmain=before.main;
const loop=s=>s.slice(s.indexOf("    for index,target in enumerate"),s.indexOf("    dependency_calls="));
c("one-entry compile/type loop literal except origin",loop(main)===loop(oldmain).replace("ORIGINAL_GUARD13_SOURCE_BUILD","ORIGINAL_GUARD14_SOURCE_BUILD"));
c("one new restorer call",Array.from(main.matchAll(/restore_original_guard13_passes\(/g)).length===1);
c("one compile loop call",Array.from(main.matchAll(/invoke_original_guard\(/g)).length===1);
c("one imported driver loop call",Array.from(main.matchAll(/import_type_audit\(/g)).length===1);
c("no historical quarantine calls",!main.includes("restore_original_guard5_quarantine(")&&!main.includes("restore_original_guard8_quarantine("));
c("all old restorers remain same order",eq(Array.from(main.matchAll(/=restore_original_guard(\d+)(?:_passes)?\(/g),x=>+x[1]),[1,2,3,4,6,7,8,9,10,11,12,13]));
c("new origin exact",main.includes('"origin":"ORIGINAL_GUARD14_SOURCE_BUILD"')&&!main.includes('"origin":"ORIGINAL_GUARD13_SOURCE_BUILD"'));
c("whole batch and cache current schemas",main.includes("P196_ORIGINAL_GUARD14_COMPLETE_BATCH_V1")&&main.includes("P196_ORIGINAL_GUARD14_FRESH_CACHE_V1"));
c("source allowed only after exact dependencies",main.includes('blockers=[x for x in target["imports"] if x not in OFFICIAL_SDK_MODULES and x not in ready]')&&main.includes('uninvoked.append(row);continue'));
c("readiness after passed imported audit",main.includes('if audit["status"]!="PASS":')&&main.includes('final["status"]="IMPORT_TYPE_AUDIT_REJECTED";dest.unlink()')&&main.includes('if final["status"]=="PASS":'));
c("aggregate success requires all nine",main.includes('return 0 if len(results)==m["counts"]["new_guard_sources"] and all(r["usable_fresh_object"] for r in results) else 1'));

const freeze=J(I.pins.freeze_inverse),fa=J(I.pins.frozen_authority),fctrl=T(I.pins.frozen_controller),fwf=T(I.pins.frozen_workflow),fbody=extract(fctrl);
c("freeze exact interface identity",eq(freeze.interface,I.pins.interface));
c("five prescribed assignments",freeze.assignment_count===5&&freeze.changes.length===5&&inter.root_freeze.exact_assignment_count===5);
const expectedChanges=[
{label:"authority.status",before:'"status": "DISABLED_AWAITING_ROOT_FREEZE"',after:'"status": "ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"'},
{label:"authority.execution_authorized",before:'"execution_authorized": false',after:'"execution_authorized": true'},
{label:"controller.PLAN_STATUS",before:'PLAN_STATUS="DISABLED_AWAITING_ROOT_FREEZE"',after:'PLAN_STATUS="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"'},
{label:"controller.AUTHORITY_PIN",before:"AUTHORITY_PIN="+JSON.stringify(I.pins.authority),after:"AUTHORITY_PIN="+JSON.stringify(I.pins.frozen_authority)},
{label:"workflow.CONTROLLER_PIN",before:"CONTROLLER_PIN="+JSON.stringify(I.pins.controller),after:"CONTROLLER_PIN="+JSON.stringify(I.pins.frozen_controller)}
];
c("freeze literal five values match independent reconstruction",eq(freeze.changes,expectedChanges));
for(const role of ["authority","controller","workflow"]){
 const z=freeze[role],ops=expectedChanges.filter(x=>x.label.startsWith(role+"."));
 c(role+" freeze full before identity",eq(z.before,I.pins[role])&&eq(pin(z.before_text),I.pins[role]));
 c(role+" freeze full after identity",eq(z.after,I.pins["frozen_"+role])&&eq(pin(z.after_text),I.pins["frozen_"+role]));
 c(role+" freeze before remote bytes",z.before_text===T(I.pins[role]));
 c(role+" freeze after remote bytes",z.after_text===T(I.pins["frozen_"+role]));
 let f=z.before_text,r=z.after_text;
 for(const x of ops){c(x.label+" independent forward unique",f.split(x.before).length===2);f=f.replace(x.before,x.after);}
 for(const x of ops.slice().reverse()){c(x.label+" independent reverse unique",r.split(x.after).length===2);r=r.replace(x.after,x.before);}
 c(role+" whole frozen forward",f===z.after_text);c(role+" whole frozen reverse",r===z.before_text);
}
const expectedAuthority=JSON.parse(JSON.stringify(a));expectedAuthority.status="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE";expectedAuthority.execution_authorized=true;
c("whole frozen authority only two fields",eq(fa,expectedAuthority));
c("frozen controller exact authority",eq(constJson(fctrl,"AUTHORITY_PIN"),I.pins.frozen_authority));
c("frozen controller exact manifest",eq(constJson(fctrl,"MANIFEST_PIN"),I.pins.manifest));
c("frozen controller status",constJson(fctrl,"PLAN_STATUS")==="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE");
c("frozen workflow exact controller",eq(JSON.parse(fwf.match(/^\s*CONTROLLER_PIN=(.+)$/m)[1]),I.pins.frozen_controller));
c("freeze all function names retained",eq(Object.keys(fbody),Object.keys(after)));
for(const k of Object.keys(after))c("frozen whole function/class literal "+k,fbody[k]===after[k]);
c("freeze exact unchanged manifest",eq(freeze.manifest,I.pins.manifest));
c("freeze exact unchanged selection",eq(freeze.selection,I.pins.selection));
c("frozen authority same nine source scope",eq(fa.source_builds,a.source_builds)&&eq(fa.counts,m.counts)&&eq(fa.selection,I.pins.selection));
c("frozen complete failure tail literal",fctrl.slice(fctrl.lastIndexOf('\nif __name__'))===source.slice(source.lastIndexOf('\nif __name__')));
const wp=J(I.pins.workflow_peer_review),wf=J(I.pins.workflow_freeze_peer);
c("independent workflow base peer exact current pins",eq(wp.inputs.workflow,I.pins.workflow)&&eq(wp.inputs.controller,I.pins.controller)&&eq(wp.inputs.interface,I.pins.interface)&&eq(wp.inputs.template,I.pins.template));
c("independent workflow base peer closed112",wp.status==="CLOSED_AUTHOR_DISABLED_SCOPE"&&wp.summary.comparisons===112&&wp.summary.findings===0);
c("independent workflow freeze exact inverse",eq(wf.freeze_inverse,I.pins.freeze_inverse));
c("independent workflow freeze exact three pins",eq(wf.subjects,{workflow:I.pins.frozen_workflow,controller:I.pins.frozen_controller,authority:I.pins.frozen_authority}));
c("independent workflow freeze closed33",wf.status==="CLOSED"&&wf.checks===33&&wf.findings.length===0&&wf.rows.every(x=>x.pass));

const api14=J(I.pins.author_api),report14=J(I.pins.author_report),dataInverse14=J(I.pins.data_inverse),ninth14=J(I.pins.ninth_append),join14=J(I.pins.author_freeze_join);
c("final API schema",api14.schema==="P196_ORIGINAL_GUARD14_COMPLETE_AUTHOR_API_V1");
c("final API entire author control pins",eq(api14.author_controls,{authority:I.pins.authority,controller:I.pins.controller,workflow:I.pins.workflow}));
c("final API entire frozen control pins",eq(api14.frozen_controls,{authority:I.pins.frozen_authority,controller:I.pins.frozen_controller,workflow:I.pins.frozen_workflow,whole_inverse:I.pins.freeze_inverse}));
for(const[k,role]of [["interface","interface"],["manifest","manifest"],["selection","selection"],["activation_template","template"],["whole_controller_inverse","inverse"],["whole_data_inverse","data_inverse"],["complete_source_bundle","source_bundle"],["complete_public_type_bundle","types"],["current_graph","graph"],["current_parent_overlay","overlay"],["ninth_append","ninth_append"],["author_review","author_report"],["root_freeze_join","author_freeze_join"]])c("final API exact "+k,eq(api14[k],I.pins[role]));
c("API exact counts and limits",eq(api14.counts,m.counts)&&eq(api14.limits,m.limits));
c("API exact controller inheritance",eq(api14.controller_inheritance,{functions:32,class:"SafeRedirect",changed_existing:["activation_guard","validate_inputs","main"],added:"restore_original_guard13_passes",runtime_install_restore_invoke_audits_bodies:"LITERAL_UNCHANGED"}));
c("API exact complete source reviews",eq(api14.source_reviews,m.source_reviews));
c("API exact 45 provider identities",eq(api14.provider_identities,graph.providers));
c("API actual original13 scope",eq(api14.original_guard13_authority,inter.original_guard13));
c("API exact helper identity",eq(api14.restoration.helper,I.helper)&&eq(api14.restoration.descriptor,I.helper_descriptor));
c("API reused closed helper peer",api14.restoration.peer.index.git_blob==="301691b736a95968291dc4983567a45f821f5d5c"&&api14.restoration.peer.comparisons===414&&api14.restoration.peer.findings===0);
for(const[i,t]of targets.entries()){
 const x=api14.subjects[i],z=Object.fromEntries(Object.entries(x).filter(([k])=>!["full_source","full_imported_type_driver","complete_public_type_rows"].includes(k)));
 c("API subject "+i+" exact complete dictionary",eq(z,t));
 c("API subject "+i+" whole source and driver",x.full_source===expected[i].source_text&&x.full_imported_type_driver===expected[i].driver_text);
 c("API subject "+i+" every whole public type",eq(x.complete_public_type_rows,types.new_modules[i].rows));
}
c("API nine whole subjects",api14.subjects.length===9);
c("API no native execution claim",api14.source_execution===0&&api14.controller_execution===0&&api14.provider_replay===0&&api14.original_endpoint_requests===0&&api14.ref_mutations===0&&api14.current_execution_status==="NO_SOURCE_OR_CONTROLLER_EXECUTION_BY_AUTHOR; ROOT_HAS_NOT_REPORTED_ACTIVATION");
c("author report no source/control change",report14.findings.length===0&&eq(report14.counts,m.counts)&&eq(report14.limits,m.limits));
c("author freeze exact reconstructed identities",eq(join14.author,api14.author_controls)&&eq(join14.frozen,api14.frozen_controls)&&eq(join14.manifest,I.pins.manifest)&&eq(join14.selection,I.pins.selection)&&join14.permitted_assignments===5);
c("ninth append first eight literal",eq(ninth14.primary_eight.targets,targets.slice(0,8))&&ninth14.first_eight_exact===true);
c("ninth append current selection and ninth identity",eq(ninth14.current_selection,I.pins.selection)&&eq(ninth14.ninth,{module:targets[8].module,source:targets[8].source,author_api:targets[8].author_api,independent_peer:targets[8].independent_peer}));
c("seven complete data inverse records",eq(dataInverse14.records.map(x=>x.name),["manifest","selection","authority","source_bundle","public_types","dependency_graph","parent_overlay"]));
const expectedData14={manifest:I.pins.manifest,selection:I.pins.selection,authority:I.pins.authority,source_bundle:I.pins.source_bundle,public_types:I.pins.types,dependency_graph:I.pins.graph,parent_overlay:I.pins.overlay};
for(const r of dataInverse14.records){
 c(r.name+" inverse exact current document",eq(r.after,expectedData14[r.name]));
 const oldRaw=T(r.before),newRaw=T(r.after),oldDoc=JSON.parse(oldRaw),newDoc=JSON.parse(newRaw);
 c(r.name+" inverse complete old bytes",eq(pin(oldRaw),r.before));
 c(r.name+" inverse complete current bytes",eq(pin(newRaw),r.after));
 c(r.name+" inverse old key order",eq(Object.keys(oldDoc),r.before_key_order));
 c(r.name+" inverse current key order",eq(Object.keys(newDoc),r.after_key_order));
 let f=JSON.parse(oldRaw),rev=JSON.parse(newRaw);
 for(const x of r.operations){
  c(r.name+" old field "+x.key,Object.prototype.hasOwnProperty.call(f,x.key)===x.before_exists&&(!x.before_exists||eq(f[x.key],x.before)));
  if(x.after_exists)f[x.key]=x.after;else delete f[x.key];
 }
 for(const x of r.operations.slice().reverse()){
  c(r.name+" new field "+x.key,Object.prototype.hasOwnProperty.call(rev,x.key)===x.after_exists&&(!x.after_exists||eq(rev[x.key],x.after)));
  if(x.before_exists)rev[x.key]=x.before;else delete rev[x.key];
 }
 const order=(o,ks)=>Object.fromEntries(ks.map(k=>[k,o[k]]));
 c(r.name+" entire JSON forward",JSON.stringify(order(f,r.after_key_order),null,2)+"\n"===newRaw);
 c(r.name+" entire JSON reverse",JSON.stringify(order(rev,r.before_key_order),null,2)+"\n"===oldRaw);
 c(r.name+" no unaccounted forward fields",eq(Object.keys(f).sort(),r.after_key_order.slice().sort()));
 c(r.name+" no unaccounted inverse fields",eq(Object.keys(rev).sort(),r.before_key_order.slice().sort()));
}

const map14=J(I.pins.author_map),append14=J(I.pins.author_append),index14=J(I.pins.author_index),handoff14=J(I.pins.author_handoff),leaves14=map14.entries.concat(append14.entries),leafPin=e=>({git_blob:e.sha,bytes:e.bytes,sha256:e.sha256}),byPath14=Object.fromEntries(leaves14.map(e=>[e.path,e])),bySha14={};
for(const e of leaves14)(bySha14[e.sha]??=[]).push(e);
c("map exact 158 plus3 paths",map14.entries.length===158&&append14.entries.length===3&&leaves14.length===161&&append14.total_base_plus_append_paths===161);
c("map paths unique",new Set(leaves14.map(e=>e.path)).size===161);
c("map declared counts",map14.counts.paths===158&&map14.counts.unique_git_blobs===new Set(map14.entries.map(e=>e.sha)).size&&map14.counts.bytes===map14.entries.reduce((n,e)=>n+e.bytes,0));
c("map root and activation exclusion",map14.root===inter.checkpoint_root&&map14.excluded_activation_path===inter.activation_path&&!byPath14[inter.activation_path]&&append14.activation_excluded===true);
c("map root frozen identities",eq(map14.root_frozen_controls,{controller:I.pins.frozen_controller,authority:I.pins.frozen_authority,workflow:I.pins.frozen_workflow}));
c("map exact manifest/selection",eq(map14.manifest,I.pins.manifest)&&eq(map14.selection,I.pins.selection));
c("append names exact",eq(append14.entries.map(e=>e.path),["AUTHOR_MAP.json","AUTHOR_INDEX.json","AUTHOR_HANDOFF.json"].map(x=>map14.root+"/"+x)));
c("append exact original map",eq(append14.base_map,I.pins.author_map));
const stage14={};
stage14[inter.workflow_path]=I.pins.frozen_workflow;
for(const[k,v]of [["CONTROLLER.py",I.pins.frozen_controller],["AUTHORITY.json",I.pins.frozen_authority],["MANIFEST.json",I.pins.manifest],["SELECTION.json",I.pins.selection],["AUTHOR_API.json",I.pins.author_api],["AUTHOR_INDEX.json",I.pins.author_index],["AUTHOR_MAP.json",I.pins.author_map],["AUTHOR_HANDOFF.json",I.pins.author_handoff],["ACTIVATION_TEMPLATE_DISABLED.json",I.pins.template]])stage14[map14.root+"/"+k]=v;
for(const[p,q]of Object.entries(stage14))c("exact stage role "+p,byPath14[p]&&eq(leafPin(byPath14[p]),q));
c("all five required activation-stage files exact",inter.root_activation.stage_must_contain.every(p=>byPath14[p]&&eq(leafPin(byPath14[p]),stage14[p])));
for(const[eidx,e]of leaves14.entries()){
 c("map safe leaf "+eidx,e.mode==="100644"&&e.type==="blob"&&/^[a-f0-9]{40}$/.test(e.sha)&&/^[a-f0-9]{64}$/.test(e.sha256)&&Number.isInteger(e.bytes)&&e.bytes>=0&&!e.path.startsWith("/")&&!e.path.split("/").some(x=>x===".."||x===".")&&!e.path.includes("\\"));
 if(I.raw[e.sha]!==undefined)c("map available exact text "+eidx,eq(pin(I.raw[e.sha]),leafPin(e)));
}
for(const[i,t]of targets.entries()){
 const prefix=map14.root+"/subjects/"+String(i).padStart(2,"0")+"-"+t.module.split(".").at(-1)+"/";
 c("map selected full source "+i,eq(leafPin(byPath14[prefix+"SOURCE.lean.txt"]),phys(t.source)));
 c("map selected exact driver "+i,eq(leafPin(byPath14[prefix+"PUBLIC_TYPES.lean.txt"]),phys(t.public_type_audit.source)));
 for(const[n,p]of [["API",t.author_api],["source peer",t.independent_peer],["driver peer",t.driver_authority.independent_peer]])c("map current authority "+i+" "+n,(bySha14[p.git_blob]||[]).some(e=>eq(leafPin(e),phys(p))));
}
const roleFn14={activation_guard:"ACTIVATION_GUARD.py.txt",validate_inputs:"VALIDATE_INPUTS.py.txt",main:"MAIN.py.txt"};
for(const[k,f]of Object.entries(roleFn14))c("map entire changed function "+k,eq(leafPin(byPath14[map14.root+"/parts/"+f]),pin(after[k]+"\n")));
for(const q of [I.helper,I.helper_descriptor,I.pins.inverse,I.pins.data_inverse,I.pins.freeze_inverse,I.pins.interface,I.pins.source_bundle,I.pins.types,I.pins.graph,I.pins.overlay,I.pins.ninth_append])c("map required current input "+q.git_blob,(bySha14[q.git_blob]||[]).some(e=>eq(leafPin(e),phys(q))));
c("map newly copied binary identities only",eq(map14.entries.filter(e=>e.role==="existing_published_original_binary_copy_no_reexecution").map(leafPin).sort((a,b)=>a.git_blob.localeCompare(b.git_blob)),r13.rows.map(x=>phys(x.object)).sort((a,b)=>a.git_blob.localeCompare(b.git_blob))));
for(const q of Object.values(r13.control_members).concat(r13.rows.flatMap(x=>Object.values(x.member_pins)))){if(q&&q.git_blob)c("map original13 input "+q.git_blob,(bySha14[q.git_blob]||[]).some(e=>eq(leafPin(e),phys(q))));}
for(const[k,r]of [["api","author_api"],["review","author_report"],["map","author_map"],["interface","interface"],["frozen_controller","frozen_controller"],["frozen_authority","frozen_authority"],["frozen_workflow","frozen_workflow"],["freeze_inverse","freeze_inverse"],["freeze_join","author_freeze_join"],["manifest","manifest"],["selection","selection"],["controller_inverse","inverse"],["data_inverse","data_inverse"]])c("final index exact "+k,eq(index14[k],I.pins[r]));
c("final handoff exact manifest/selection",eq(handoff14.unchanged,{manifest:I.pins.manifest,selection:I.pins.selection}));
c("final handoff exact controls",eq(handoff14.frozen,{controller:I.pins.frozen_controller,authority:I.pins.frozen_authority,workflow:I.pins.frozen_workflow,inverse:I.pins.freeze_inverse,join:I.pins.author_freeze_join}));
c("final handoff exact index/API/map",eq(handoff14.author_index,I.pins.author_index)&&eq(handoff14.author_api,I.pins.author_api)&&eq(handoff14.complete_map,I.pins.author_map));
c("final author release counts exact",eq(index14.counts,{sources:9,source_bytes:72466,source_audits:62,public_types:73,copied_providers:45,copied_object_bytes:38984712,copied_source_audits:430,copied_public_types:394})&&eq(handoff14.counts,index14.counts));
c("final maps no code or ref execution claim",map14.source_execution===0&&map14.controller_execution===0&&map14.provider_replay===0&&map14.ref_mutation===0&&append14.source_execution===0&&append14.ref_mutation===0);

return out;
}
async function loadGuard14Material(inputs, readImmutableText) {
  const raw={};
  for (const entry of inputs.input_catalogue) {
    const text=await readImmutableText(entry.pin.git_blob);
    if (!Guard14Hash.equal(Guard14Hash.textPin(text),entry.pin)) throw new Error("Immutable text identity mismatch: "+entry.pin.git_blob);
    raw[entry.pin.git_blob]=text;
  }
  return {...inputs.material,raw};
}
