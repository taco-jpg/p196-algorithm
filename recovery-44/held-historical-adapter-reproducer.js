return function(H,sourceRaw,external){
const S=JSON.parse(sourceRaw),checks=[];const need=(x,m)=>{if(!x)throw Error("SOURCE:"+m);checks.push(m);},same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pinEq=(a,b)=>a&&b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
need(S.schema==="p196.fixed73.strict-historical-manifests-source.v1","source schema");
const R={},byBlob=new Map();let externalBytes=0;
for(const r of S.records){need(!Object.hasOwn(R,r.role),"unique role:"+r.role);const body=Object.hasOwn(r,"inline_utf8")?r.inline_utf8:external[r.role];need(typeof body==="string"&&pinEq(H.pin(body),r.identity),"whole role:"+r.role);R[r.role]=body;byBlob.set(r.identity.git_blob,body);if(!Object.hasOwn(r,"inline_utf8"))externalBytes+=r.identity.bytes;}
need(Object.keys(R).length===S.record_count,"complete role domain");
const candidates=JSON.parse(R["manifest-candidates.json"]),originals={};
for(const c of candidates){const role="original/"+c.tuple[2]+".json";need(Object.hasOwn(R,role),"whole original:"+c.index);originals[c.tuple[2]]=R[role];}
need(candidates.length===22&&Object.keys(originals).length===22,"22 complete original bodies");
const built=new Function(R["binding-builder.js"])()(H,candidates,originals);
need(built.bindings_raw===R["fixed_interval_manifest_bindings.json"],"complete exact binding replay");
need(JSON.stringify(built.derivation,null,2)+"\n"===R["binding-derivation.json"],"complete exact derivation replay");
const fixture=JSON.parse(R["fixture-delivery.json"]);need(fixture.whole_hosted===false&&fixture.schema==="p196.lossless-bounded-UTF8-delivery.v1"&&pinEq(H.pin(built.fixture_raw),fixture.whole),"computed whole fixture/hosted part distinction");
let offset=0,bytes=0;for(const [i,p]of fixture.parts.entries()){need(p.sequence===i+1&&p.utf16_start===offset&&p.byte_offset===bytes&&p.identity.bytes<=650000,"fixture partition range:"+i);const body=built.fixture_raw.slice(p.utf16_start,p.utf16_end);need(pinEq(H.pin(body),p.identity),"fixture exact whole part:"+i);offset=p.utf16_end;bytes+=p.identity.bytes;}
need(offset===built.fixture_raw.length&&bytes===fixture.whole.bytes&&fixture.parts.length===14,"complete fixture forward/inverse");
const proposal=new Function(R["origin-builder.js"])()(H,R["matrix-codec.js"],R["current-path-version-matrix.json"],candidates,built.bindings_raw,R["old-bindings.json"],R["current-native-source.json"],S.proposed_source_outputs);
need(JSON.stringify(proposal,null,2)+"\n"===R["origin-proposal.json"],"complete20 origin/two preserved-owner/13 native-input derivation");
const table=JSON.parse(built.bindings_raw),models=new Function(R["qualified-structural-models.js"])()(H,originals,table);
need(JSON.stringify(models,null,2)+"\n"===R["qualified-model-result.json"],"exact qualified structural models");
need(models.whole_bodies===22&&models.qualified_negative_models.length===14&&models.conditions===8128,"qualified model domain");
const correspondence=JSON.parse(R["source-correspondence.json"]);
for(const pair of correspondence.pairs){
 const a=byBlob.get(pair.before_identity.git_blob),b=byBlob.get(pair.after_identity.git_blob);
 need(typeof a==="string"&&typeof b==="string"&&pinEq(H.pin(a),pair.before_identity)&&pinEq(H.pin(b),pair.after_identity),"complete correspondence bodies:"+pair.role);
 let x=0,y=0,f="",r="";for(const s of pair.spans){need(Number.isInteger(s.before_start_utf16)&&Number.isInteger(s.after_start_utf16)&&s.before_start_utf16>=x&&s.after_start_utf16>=y,"ordered correspondence span");need(a.slice(s.before_start_utf16,s.before_start_utf16+s.before.length)===s.before&&b.slice(s.after_start_utf16,s.after_start_utf16+s.after.length)===s.after&&a.slice(x,s.before_start_utf16)===b.slice(y,s.after_start_utf16),"literal correspondence span/boundary");f+=a.slice(x,s.before_start_utf16)+s.after;r+=b.slice(y,s.after_start_utf16)+s.before;x=s.before_start_utf16+s.before.length;y=s.after_start_utf16+s.after.length;}
 need(f+a.slice(x)===b&&r+b.slice(y)===a&&pair.whole_forward_inverse===true,"complete source inverse:"+pair.role);
}
const before=R["old-dispatcher.py"],after=R["audit_checkpoints.py"];
need(correspondence.pairs[0].role==="dispatcher-only-two-additive-spans"&&correspondence.pairs[0].spans.length===2,"two dispatcher insertions only");
for(const line of [correspondence.original_native43_dispatch.import,correspondence.original_native43_dispatch.call])need(before.split(line).length===2&&after.split(line).length===2,"literal original Native43 dispatch");
const oldCall="or inspect_fixed_original_manifests(name, value, rows, root=ROOT, validator_role=validator_role)",newCall="or inspect_fixed_interval_manifests(name, value, rows, root=ROOT, validator_role=validator_role)";
need(after.indexOf(correspondence.original_native43_dispatch.call)<after.indexOf(newCall)&&after.indexOf(newCall)<after.indexOf(oldCall),"existing Native43/new finite/old finite dispatch order");
for(const row of correspondence.unchanged){const body=byBlob.get(row.identity.git_blob);need(typeof body==="string"&&pinEq(H.pin(body),row.identity)&&row.change==="none","whole unchanged maintained source:"+row.path);}
need(pinEq(H.pin(R["old-helper.py"]),{git_blob:"a2b53bcf249a9f3125cd7a260808ca4e5b954ec7",bytes:31784,sha256:"2191c6507114146162374487f3ac919bc00fae1c4a178107d61781c19145f9f1"}),"unchanged original finite inspector");
const helper=R["audit_fixed_interval_manifests.py"],tests=R["test_audit_fixed_interval_manifests.py"];
need(helper.includes('import audit_fixed_original_manifests as B')&&helper.includes('MAX_BODY = 1270677')&&R["old-helper.py"].includes("MAX_BODY = 1048576"),"separate exact new inverse-size domain; old cap literal");
need(!/\b(?:import|from)\s+(?:subprocess|urllib|requests|http|socket)\b/.test(helper),"new helper has no external/native process import");
need(helper.includes('if any(original_role in row["original_roles"] for row in B.bindings().values()):\n        return None'),"old role delegation remains literal");
need(helper.includes('maximum = max(row["identity"]["bytes"] for row in candidates)')&&helper.includes('raw = B.read_regular(root, name, maximum)'),"selected exact-body cap and original safe reader");
need(helper.includes('"native_acceptance": False')&&helper.includes('"canonical_module_verified": False')&&helper.includes('"source_or_object_execution": False')&&helper.includes('"runtime_authority_granted": False'),"schema-only result qualifications");
const testNames=Array.from(tests.matchAll(/^    def (test\d\d_[A-Za-z0-9_]+)\(/gm),x=>x[1]);
need(testNames.length===new Set(testNames).size&&testNames.length===66,"66 distinct owned Python methods");
need(tests.includes('"tests_expected": 66')&&tests.includes("result.testsRun == 66 and len(names) == 66 and not result.skipped")&&!/@unittest\.skip|self\.skipTest/.test(tests),"all66 actual cases required, no skips");
need((R["old-tests.py"].match(/^    def test\d\d_/gm)||[]).length===56,"all56 prior methods remain whole literal");
const paths=S.proposed_source_outputs.map(x=>x.path);
need(paths.length===4&&new Set(paths).size===4&&S.proposed_source_outputs.filter(x=>x.operation==="A").length===3&&S.proposed_source_outputs.filter(x=>x.operation==="M").length===1,"exact three-addition/one-modification proposal");
for(const row of S.proposed_source_outputs){need(byBlob.has(row.after.git_blob)&&pinEq(H.pin(byBlob.get(row.after.git_blob)),row.after),"whole output:"+row.path);if(row.before)need(pinEq(H.pin(before),row.before),"exact dispatcher beforeimage");}
need(S.actual_python_cases.status==="UNRUN"&&S.actual_python_cases.required_count===66&&S.runtime_authority_granted===false&&S.original_endpoint_requests===0&&S.ref_updates.length===0,"actual execution/ref/endpoint qualifications");
need(proposal.bindings.length===20&&proposal.unchanged_existing_origins.length===2&&proposal.native_boundary.all_thirteen_complete_fixed_records.length===13,"finite exact original context/native boundary");
for(const row of proposal.bindings){need(row.metadata_after.reference_policy==="historical"&&row.metadata_after.immutable_evidence===true&&row.metadata_after.post_baseline_origin.reference_policy==="historical","explicit frozen historical context:"+row.path);}
const partial=Object.values(table).flatMap(x=>x.incomplete_identity_fields);need(partial.length===2&&partial.every(x=>x.identity.sha256===null),"two prior null hashes remain incomplete");
const retained=JSON.parse(R["absent-value-observation.json"]);need(retained.original_bytes_changed===false&&retained.rows.length===4,"genuine omitted-before-field observation retained");
return{schema:"p196.fixed73.strict-historical-manifests-source-replay.v1",status:"PASS_SOURCE_ONLY",package_conditions:checks.length,records:S.record_count,external_bytes_authenticated:externalBytes,original_bodies:22,original_roles:31,derived_origin_rows:20,unchanged_prior_origin_owners:2,protected_native_inputs:13,qualified_model_conditions:models.conditions,qualified_negative_models:14,required_actual_Python_cases:66,actual_Python_status:"UNRUN",complete_outputs:{bindings:H.pin(built.bindings_raw),fixture:H.pin(built.fixture_raw),origins:H.pin(R["origin-proposal.json"]),qualified_models:H.pin(R["qualified-model-result.json"])},checks,qualification:"Exact whole source/control/body bindings, finite origin derivation, original typed/status structure and full source/fixture inverses. This does not execute Python, Lean, a public validation gate, an original Actions request or a ref write."};
};