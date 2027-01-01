return function(H,T,sourceRaw,raws){
"use strict";
const S=JSON.parse(sourceRaw);let checks=0;
const need=(v,m)=>{checks++;if(!v)throw Error("FIXED176_SOURCE:"+m);};
const obj=v=>v!==null&&!Array.isArray(v)&&typeof v==="object";
const sorted=v=>Array.isArray(v)?v.map(sorted):obj(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,sorted(v[k])])):v;
const same=(a,b)=>JSON.stringify(sorted(a))===JSON.stringify(sorted(b));
const pin=(raw,expected,label)=>need(typeof raw==="string"&&same(H.pin(raw),expected),"whole "+label);
const inline=(v,label)=>{pin(v.complete_utf8,v.identity,label);return v.complete_utf8;};
function strictJSON(raw,label){
 let at=0,nodes=0,depthMax=0,numbers=0;
 const numberRX=/-?(?:0|[1-9][0-9]*)(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?/y;
 const ws=()=>{while(at<raw.length&&/[\x20\t\r\n]/.test(raw[at]))at++;};
 const string=()=>{const start=at++;let done=false;while(at<raw.length){const c=raw[at++];if(c==='\\'){at++;continue;}if(c==='"'){done=true;break;}}need(done,"terminated JSON string "+label);return JSON.parse(raw.slice(start,at));};
 function value(depth){ws();need(++nodes<=200000&&depth<=64,"strict JSON bounds "+label);depthMax=Math.max(depthMax,depth);const c=raw[at];
  if(c==='"')return string();
  if(c==="{"){at++;ws();const result={},seen=new Set();if(raw[at]==="}"){at++;return result;}for(;;){ws();need(raw[at]==='"',"JSON key "+label);const k=string();need(!seen.has(k),"no duplicate decoded JSON key "+label);seen.add(k);ws();need(raw[at++]===":","JSON colon");Object.defineProperty(result,k,{value:value(depth+1),enumerable:true,writable:true,configurable:true});ws();const d=raw[at++];if(d==="}")return result;need(d===",","JSON object delimiter");}}
  if(c==="["){at++;ws();const result=[];if(raw[at]==="]"){at++;return result;}for(;;){result.push(value(depth+1));ws();const d=raw[at++];if(d==="]")return result;need(d===",","JSON array delimiter");}}
  for(const [text,v]of [["true",true],["false",false],["null",null]])if(raw.startsWith(text,at)){at+=text.length;return v;}
  numberRX.lastIndex=at;const m=numberRX.exec(raw);need(!!m,"finite JSON number");at+=m[0].length;const n=Number(m[0]);need(Number.isSafeInteger(n)&&!/[.eE]/.test(m[0]),"selected original numbers are literal safe integers");numbers++;return n;
 }
 const v=value(0);ws();need(at===raw.length,"complete JSON consumed "+label);need(same(v,JSON.parse(raw)),"strict JSON equivalence");return {value:v,nodes,maximum_depth:depthMax,integer_tokens:numbers};
}
need(S.schema==="p196.fixed176.strict-historical-adapter-source.v1"&&S.status==="SOURCE_ONLY_REVIEWABLE_NO_PYTHON_OR_PRODUCTION_ADMISSION","source schema");
need(S.base.commit==="446eaafa53a7ea7d1ad8b3bc267f35efa8eca72e"&&S.base.tree==="91185b9d720fd3124b5c359c635a75c2fc9d03db"&&S.base.files===124126&&S.base.active_Lean==="5fa6e4f639ddea7b55ff360eb034c0b1af605d3f","fixed current base");
need(S.external_inputs.length===38&&new Set(S.external_inputs.map(x=>x.role)).size===38&&Object.keys(raws).length===38,"complete external domain");
for(const r of S.external_inputs)pin(raws[r.role],{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob},r.role);
for(const [k,v]of Object.entries(S.builders))inline(v,"builder "+k);
for(const [k,v]of Object.entries(S.providers))inline(v,"provider "+k);
for(const [k,v]of Object.entries(S.expected))inline(v,"expected "+k);
for(const [i,v]of S.prior_corrections.entries())inline(v,"retained preseal correction "+i);
inline(S.fixtures,"fixture index");
need(S.files.length===4&&S.files.filter(x=>x.op==="M").length===1&&S.files.filter(x=>x.op==="A").length===3,"3A1M only");
const paths=["tools/audit_fixed177_manifests.py","tools/audit_fixed176_manifests.py","tools/fixed176_manifest_bindings.json","tools/tests/test_audit_fixed176_manifests.py"];
need(same(S.files.map(x=>x.path),paths),"exact path scope");const bodies={};
for(const f of S.files){bodies[f.path]=inline(f.after,"after "+f.path);if(f.before)inline(f.before,"before "+f.path);else need(f.op==="A","no invented predecessor");}
const parent=S.files[0],span=parent.spans[0];
need(parent.before.identity.git_blob==="e618294ac4bbbadf3a0513793be6bd3ba7d61a6f"&&parent.before.identity.bytes===41191,"literal prior parent");
need(parent.spans.length===1&&span.before===""&&span.offset_utf16===parent.before.complete_utf8.length&&span.offset_utf8===parent.before.identity.bytes&&H.pin(span.after).bytes===506,"one 506-byte append");
need(parent.after.complete_utf8===parent.before.complete_utf8+span.after&&parent.after.complete_utf8.slice(0,-span.after.length)===parent.before.complete_utf8,"whole exact parent inverse");
need(span.after==="\n\n# Additive fixed176 historical admission; the complete predecessor remains literal.\n_fixed176_predecessor_inspect = inspect\n\ndef inspect(name, value, rows, *, root, validator_role=None):\n    from audit_fixed176_manifests import inspect as inspect_fixed176\n    observed = inspect_fixed176(name, value, rows, root=root, validator_role=validator_role)\n    if observed is not None:\n        return observed\n    return _fixed176_predecessor_inspect(name, value, rows, root=root, validator_role=validator_role)\n","exact lazy additive dispatch");
const buildRaws={locator:raws.locator,membership:raws.membership,dependency_routes:raws.dependency_routes};
const originalRows=JSON.parse(bodies["tools/fixed176_manifest_bindings.json"]);
const all=[...originalRows.manifests,...originalRows.nonautomatic,...originalRows.local_dependencies];
need(all.length===23,"23 exact original/local bodies");
const jsonCensus=[];
for(const r of all){buildRaws[r.identity.git_blob]=raws[r.identity.git_blob];const result=strictJSON(raws[r.identity.git_blob],r.identity.git_blob);jsonCensus.push({identity:r.identity,nodes:result.nodes,maximum_depth:result.maximum_depth,integer_tokens:result.integer_tokens});}
const table=new Function(S.builders["table-builder"].complete_utf8)()(H,buildRaws);
need(table.raw===bodies["tools/fixed176_manifest_bindings.json"],"complete deterministic table reconstruction");
need(table.counts.automatic_bodies===15&&table.counts.automatic_roles===19&&table.counts.other_bodies===8&&table.counts.whole_bytes===4236874,"exact original admission domain");
const helper=bodies["tools/audit_fixed176_manifests.py"],tests=bodies["tools/tests/test_audit_fixed176_manifests.py"];
function constant(name){const line=helper.split("\n").find(x=>x.startsWith(name+" = json.loads("));need(!!line,"constant "+name);return JSON.parse(JSON.parse(line.slice((name+" = json.loads(").length,-1)));}
need(same(constant("DATA_PIN"),table.identity)&&same(constant("EXPECTED"),table.expected)&&same(constant("NONAUTOMATIC"),table.nonautomatic),"whole generated runtime constants");
const deps=constant("DEPENDENCIES");need(Object.keys(deps).length===3,"three literal strict dependencies");
need(same(deps["audit_fixed_original_manifests.py"],H.pin(raws.prior_base))&&same(deps["audit_fixed99_ffba_manifests.py"],H.pin(raws.prior_ffba))&&same(deps["audit_fixed177_manifests.py"],parent.after.identity),"whole dependency hashes");
for(const literal of ["MAX_BODY = 1270677","MAX_TABLE = 540582","MAX_NODES = 200000","MAX_DEPTH = 64","_TABLE = None"])need(helper.includes(literal),"unchanged bound "+literal);
for(const forbidden of ["import subprocess","import urllib","urlopen(","Popen(","subprocess.run(","os.system(","eval(","exec("])need(!helper.includes(forbidden),"no execution/network "+forbidden);
const functions=[...helper.matchAll(/^def ([a-zA-Z_]\w*)\(/gm)].map(m=>m[1]);
need(functions.length===25&&new Set(functions).size===25,"complete helper function domain");
for(const fn of ["verify_guard_control","verify_guard_cache","apply_guard31","apply_guard32","verify_one_inverse","verify_inverse","verify_ffba_dependency","verify_continuation","verify_ffba","inspect"])need(functions.includes(fn),"strict validator "+fn);
need(helper.includes('F.equal(B.identity(F.canonical(value[key])), pin)')&&helper.includes('F.equal(parsed, value)')&&helper.includes('F.equal(B.identity(raw), pin)'),"complete raw/typed/field identities");
need(helper.includes('schema") == STRUCTURED_SCHEMA')&&helper.includes('key != "patch"')&&helper.includes("F.scan(forward)")&&helper.includes("F.scan(backward)"),"specific encoded grammar and full decoded identity validation");
for(const k of ["native_acceptance","proof_promotion","runtime_authority_granted","current_origin_profile_admitted"])need(helper.includes('"'+k+'": False'),"no promotion "+k);
need(helper.includes('"historical_recorded_new_guard_objects": len(fresh)')&&helper.includes('"original_outcomes_require_separate_adoption_records": True'),"original cache claims qualified");
const names=[...tests.matchAll(/^    def (test[0-9]{2}_\w+)\(/gm)].map(x=>x[1]);need(names.length===40&&new Set(names).size===40&&names.every((n,i)=>n.startsWith("test"+String(i+1).padStart(2,"0")+"_")),"40 exact new method names");
for(const l of ["result.testsRun == 40","result.started_ids == expected","result.passed_ids == expected","not result.skipped","not result.expectedFailures","not result.unexpectedSuccesses","sum(map(len, cls.raw.values())) != 4236874","importlib.import_module(name[:-3])","FIXED176_ACTUAL_CASES "])need(tests.includes(l),"actual runtime obligation "+l);
for(const [role,count]of [["prior_test66",66],["prior_test51",40],["prior_test99",40],["prior_testffba",40],["prior_test177",40]]){const methods=[...raws[role].matchAll(/^    def (test\w+)\(/gm)].map(x=>x[1]);need(methods.length===count,"literal prior method count "+role);need(tests.includes(H.pin(raws[role]).git_blob),"new test binds whole predecessor "+role);}
need(same(S.preservation,{old_tables:6,old_historical_case_methods:226,dispatcher_literal:true,interval_helper_literal:true,existing_fixed177_body_literal_prefix:true,existing_limits_literal:true,prior54_requests_literal:true,pending_fixed177_six_requests_unchanged:true,core_and_writer_controls_unchanged:true,all_historical_payloads_literal:true,all_Lean_and_math_literal:true}),"literal preservation declarations");
const providerRaws=Object.fromEntries(Object.entries(S.providers).map(([k,v])=>[k,v.complete_utf8]));
const proposed=new Function(S.builders["physical-builder"].complete_utf8)()(H,T,providerRaws,bodies);
need(JSON.stringify(proposed,null,2)+"\n"===S.expected.physical.complete_utf8,"whole computed proposal/native inverse");
const tools=JSON.parse(providerRaws.tools),oldTests=JSON.parse(providerRaws.tests),root=JSON.parse(providerRaws.root);
for(const [path,role]of [["audit_fixed_original_manifests.py","prior_base"],["audit_fixed99_ffba_manifests.py","prior_ffba"],["audit_fixed_interval_manifests.py","prior_interval"],["audit_checkpoints.py","prior_dispatcher"]]){const e=tools.tree.find(x=>x.path===path),p=H.pin(raws[role]);need(e.mode==="100644"&&e.type==="blob"&&e.sha===p.git_blob&&e.size===p.bytes,"whole unchanged current control "+path);}
for(const [file,role]of [["test_audit_fixed_interval_manifests.py","prior_test66"],["test_audit_fixed51_manifests.py","prior_test51"],["test_audit_fixed99_manifests.py","prior_test99"],["test_audit_fixed99_ffba_manifests.py","prior_testffba"],["test_audit_fixed177_manifests.py","prior_test177"]]){const e=oldTests.tree.find(x=>x.path===file),p=H.pin(raws[role]);need(e.mode==="100644"&&e.sha===p.git_blob&&e.size===p.bytes,"whole unchanged test current tuple "+file);}
need(root.tree.find(e=>e.path==="lean").sha===S.base.active_Lean,"whole active Lean boundary literal");
const fixture=JSON.parse(S.fixtures.complete_utf8);need(fixture.files.length===23&&fixture.whole_original_bytes===4236874&&new Set(fixture.files.map(r=>r.identity.git_blob)).size===23,"fixture domain");
for(const f of fixture.files){const r=all.find(x=>x.identity.git_blob===f.identity.git_blob);need(!!r&&same(f.identity,r.identity)&&f.canonical_path===r.canonical_path&&same(f.original_roles,r.original_roles)&&f.file==="originals/"+f.identity.git_blob+".json","complete local fixture pin");}
const data=new Function(S.builders["data-model-source"].complete_utf8)()(H,buildRaws,table.raw);
const semantic=new Function(S.builders["semantic-model-source"].complete_utf8)()(H,buildRaws,table.raw);
need(JSON.stringify(data,null,2)+"\n"===S.expected.data_model.complete_utf8,"exact four inverse/model result");
need(JSON.stringify(semantic,null,2)+"\n"===S.expected.semantic_model.complete_utf8,"exact original semantic result");
const origins=JSON.parse(S.expected.origin_proposal.complete_utf8),old54=JSON.parse(raws.prior54_requests),loc=JSON.parse(raws.locator);
need(origins.requests.length===15&&origins.new_original_manifest_roles===19&&old54.length===54&&origins.prior54_requests_unchanged===true,"precise separate fifteen origin requests");
need(same(origins.prior54,H.pin(raws.prior54_requests))&&new Set(origins.requests.map(r=>r.path)).size===15,"literal prior54 and unique new owners");
for(const r of origins.requests){const binding=table.table.manifests.find(x=>x.canonical_path===r.path),old=loc.records.find(x=>x.tuple[2]===r.identity.git_blob);need(!!binding&&same(binding.identity,r.identity)&&r.mode==="100644"&&!old54.some(x=>x.path===r.path),"exact new current owner");const original=old.originals.find(x=>x.path===r.post_baseline_origin.source_path);need(!!original&&original.occurrences.some(x=>x.commit===r.post_baseline_origin.source_commit&&x.side==="after"&&["A","M"].includes(x.kind))&&r.post_baseline_origin.source_blob===r.identity.git_blob&&r.post_baseline_origin.source_mode===r.mode&&r.post_baseline_origin.reference_policy==="historical","complete original role/context");}
const status=JSON.parse(raws.guard32_supplement),cache=JSON.parse(raws["90d1819ba0557825a22879c1ff8801f979b912bd"]),control=JSON.parse(raws["0e1741c32a770d82578ee8306daa698c18bb3b05"]),join=JSON.parse(S.expected.guard32_cache_join.complete_utf8);
need(status.sources.length===17&&status.prior_classification_bytes_unchanged===true&&status.original_scope.separate_official_object_checker===false,"closed original Guard32 boundary");
for(const row of status.sources){const planned=control.build_order[row.index];need(row.module===planned.module&&same(row.source,planned.source),"whole Guard32 source join");}
const accepted=status.sources.filter(r=>r.source_process_pass&&r.imported_type_process_pass);need(accepted.length===4&&cache.verified_new_guard_objects.length===4&&join.joins.length===4,"four recorded original objects");
for(const row of cache.verified_new_guard_objects){const r=accepted.find(x=>x.module===row.module);need(!!r&&same(r.source,row.fresh.source)&&same(r.fresh_original_object,row.fresh.object)&&r.separate_official_object_checker===false&&r.current_canonical_acceptance===false,"original object disposition join");}
need(status.totals.rejected_sources===2&&status.totals.explicit_uninvoked===11&&status.totals.full_public_types_reported===29&&status.totals.ordered_source_audits_reported===21&&same(join.totals,status.totals),"complete rejected/uninvoked/type/audit totals");
need(S.documentation_scope.edits_in_this_packet===0&&S.documentation_scope.owner==="recovery_source_review"&&S.documentation_scope.existing_pending_at_cut_documents_literal===true,"separate documentation owner");
const rootComposition=JSON.parse(raws.root_composition);need(rootComposition.after.commit===S.base.commit&&rootComposition.after.tree===S.base.tree&&rootComposition.after.files===124126&&rootComposition.main_updated===false,"qualified Root actual composition");
need(S.actions.original_endpoint_requests===0&&S.actions.Python_execution===0&&S.actions.Lean_execution===0&&S.actions.ref_mutations===0&&S.actions.main_mutations===0,"no execution/ref claims");
return {schema:"p196.fixed176.strict-source-replay.v1",status:"PASS_SOURCE_DATA_ONLY",SOURCE:H.pin(sourceRaw),source_conditions:checks,whole_external_inputs:S.external_inputs.length,whole_external_bytes:S.external_inputs.reduce((n,r)=>n+r.bytes,0),strict_original_json:jsonCensus,inverse_data_conditions:data.checks,qualified_JS_models:data.qualified_models.length,semantic_data_conditions:semantic.checks,new_case_methods:names,old_case_methods_literal:226,physical:{base:proposed.before,computed_after:proposed.after,operations:proposed.operations,counts:proposed.counts,inverse:proposed.inverse},separate_origin_requests:15,prior54_unchanged:true,Python_executed:false,native_executed:false,production_origin_profile_selected:false,qualifications:S.qualifications};
};