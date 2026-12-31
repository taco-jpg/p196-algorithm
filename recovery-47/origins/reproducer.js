return function checkOrigin24(H,sourceRaw,externalByRole){
"use strict";
const S=JSON.parse(sourceRaw),checks=[],models=[],stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}",same=(a,b)=>stable(a)===stable(b),need=(n,b)=>{checks.push({name:n,pass:!!b});if(!b)throw Error(n);};
need("SOURCE schema",S.schema==="p196.public-manifest.exact24-origin.SOURCE.v1");
need("source-only null slots",S.current_actual108===null&&S.Root_selection===null&&S.current_original_membership===null&&S.current_target_membership===null&&S.production_map===null&&S.native_acceptance===false&&S.ref_updates.length===0);
need("unchanged96MiB",S.maximum_manifest_bytes===100663296);
const R={};need("complete15 inline roles",S.records.length===15&&new Set(S.records.map(r=>r.role)).size===15);
for(const r of S.records){need("whole inline:"+r.role,typeof r.complete_utf8==="string"&&same(H.pin(r.complete_utf8),r.identity));R[r.role]=r.complete_utf8;}
need("two exact external roles",S.external_records.length===2&&same(Object.keys(externalByRole).sort(),S.external_records.map(r=>r.role).sort()));
for(const r of S.external_records){need("whole external:"+r.role,same(H.pin(externalByRole[r.role]),r.identity));R[r.role]=externalByRole[r.role];}
const O=JSON.parse(R["predecessor-SOURCE"]),W=JSON.parse(R["writer-compatibility-SOURCE"]),oldRows=Object.fromEntries(O.records.map(r=>[r.role,r])),writerRows=Object.fromEntries(W.records.map(r=>[r.role,r]));
function whole(map,role){const r=map[role];need("whole operative dependency:"+role,!!r&&typeof r.complete_utf8==="string"&&same(H.pin(r.complete_utf8),r.identity));return r.complete_utf8;}
const core20=whole(oldRows,"current/core-origin-compact.py"),tests100=whole(oldRows,"current/tests100.py"),oldContextRaw=whole(oldRows,"interface/context.json"),oldMapRaw=whole(oldRows,"interface/tests100.json"),proposal20Raw=whole(oldRows,"context/proposal.json");
const core=R["current/core.py"],tests=R["current/tests.py"],context=JSON.parse(R["current/context.json"]),oldContext=JSON.parse(oldContextRaw),map=JSON.parse(R["current/test-map.json"]),oldMap=JSON.parse(oldMapRaw),proposal=JSON.parse(R["context/proposal24.json"]),dest=JSON.parse(R["context/destinations.json"]),sidecar=JSON.parse(R["context/new-sidecar.json"]),cor=JSON.parse(R["evidence/correspondence.json"]),measurement=JSON.parse(R["evidence/capacity-lineage.json"]);
const generated=new Function(R["context/proposal-builder.js"])()(H,proposal20Raw,R["context/destinations.json"],R["context/new-sidecar.json"]);
need("exact18 proposal derivation",generated.raw===R["context/proposal24.json"]&&JSON.stringify(generated.result,null,2)+"\n"===R["context/proposal-result.json"]&&generated.result.conditions===18);
need("precise current24 domain",proposal.bindings.length===24&&dest.rows.length===4&&Object.keys(sidecar).length===4&&proposal.existing_bound===20&&proposal.requested_bound===24&&proposal.additional_owner_count===4&&proposal.additional_original_role_count===5);
const oldProposal=JSON.parse(proposal20Raw);
need("all20 whole proposal rows remain literal",JSON.stringify(proposal.bindings.slice(0,20),null,2)+"\n"===JSON.stringify(oldProposal.bindings,null,2)+"\n");
need("both old origin owners remain literal",same(proposal.unchanged_existing_origins,oldProposal.unchanged_existing_origins)&&proposal.unchanged_existing_origins.length===2);
const requestRows=proposal.bindings.map(b=>({path:b.path,identity:b.identity,mode:b.mode,post_baseline_origin:b.metadata_after.post_baseline_origin})),ctx=context.context_fields,profile=ctx.post_baseline_origin_profile;
need("exact full24 request projection",same(ctx.post_baseline_origins,requestRows)&&ctx.post_baseline_origins.length===24&&new Set(requestRows.map(r=>r.path)).size===24);
need("old20 exact complete request bytes",JSON.stringify(ctx.post_baseline_origins.slice(0,20),null,2)+"\n"===JSON.stringify(oldContext.context_value,null,2)+"\n");
need("only two current plan fields",same(Object.keys(ctx).sort(),["post_baseline_origin_profile","post_baseline_origins"]));
need("exact bound profile",same(Object.keys(profile).sort(),["request_count","request_identity","schema"])&&profile.schema==="p196.public-manifest.exact24-origins.v1"&&profile.request_count===24&&Number.isSafeInteger(profile.request_count));
need("canonical whole request body",R["context/canonical-requests.json"]===stable(requestRows)&&same(H.pin(R["context/canonical-requests.json"]),profile.request_identity));
need("separate default20 exact24 contracts",context.default_without_profile_limit===20&&context.selected_profile_exact_count===24&&context.previous20_unchanged===true&&context.additional_owner_count===4&&context.additional_role_count===5);
need("context is still inert",context.Root_original_snapshot_binding===null&&context.current_target_membership===null&&context.current_runtime_unowned_proof===null&&context.current_core_adoption===null&&context.current_actual108===null);
need("exact context dependencies",same(context.prior20_context,H.pin(oldContextRaw))&&same(context.proposal24,H.pin(R["context/proposal24.json"]))&&same(context.destination_locator,H.pin(R["context/destinations.json"])));
for(let i=0;i<24;i++){const r=requestRows[i],b=proposal.bindings[i],o=b.selected_original_occurrence;need("selected exact original occurrence:"+i,o.commit===r.post_baseline_origin.source_commit&&o.original_path===r.post_baseline_origin.source_path&&o.kind==="A"&&o.side==="after");need("selected whole payload metadata:"+i,r.identity.git_blob===r.post_baseline_origin.source_blob&&r.mode===r.post_baseline_origin.source_mode&&r.post_baseline_origin.reference_policy==="historical"&&r.mode==="100644"&&Number.isSafeInteger(r.identity.bytes));}
for(let i=0;i<4;i++){const b=proposal.bindings[20+i],d=dest.rows[i],s=sidecar[d.tuple[2]];need("new exact locator:"+i,b.path===d.path&&same([b.mode,"blob",b.identity.git_blob,b.identity.bytes],d.tuple)&&same(b.identity,s.identity));need("all alternate role occurrences:"+i,same(b.all_original_role_versions.map(v=>v.path),d.original_versions.map(v=>v.path))&&same(s.original_roles,d.original_versions.map(v=>v.path)));}
need("five historical roles one current owner each",proposal.bindings.slice(20).reduce((n,b)=>n+b.all_original_role_versions.length,0)===5&&new Set(proposal.bindings.slice(20).map(b=>b.path)).size===4);
need("four exact complete inverse pairs",cor.full_pairs===4&&cor.spans===4&&cor.pairs.length===4&&cor.cap===100663296);
const before={core:core20,tests:tests100,context:oldContextRaw,"test-map":oldMapRaw},after={core,tests,context:R["current/context.json"],"test-map":R["current/test-map.json"]};
for(const p of cor.pairs){need("pair before:"+p.role,same(H.pin(before[p.role]),p.before));need("pair after:"+p.role,same(H.pin(after[p.role]),p.after));let f=before[p.role],r=after[p.role];for(const e of p.steps){need("exact forward preimage:"+p.role,f.slice(e.offset_utf16,e.offset_utf16+e.old.length)===e.old);f=f.slice(0,e.offset_utf16)+e.new+f.slice(e.offset_utf16+e.old.length);}for(const e of [...p.steps].reverse()){need("exact inverse preimage:"+p.role,r.slice(e.offset_utf16,e.offset_utf16+e.new.length)===e.new);r=r.slice(0,e.offset_utf16)+e.old+r.slice(e.offset_utf16+e.new.length);}need("whole inverse:"+p.role,r===before[p.role]&&f===after[p.role]);}
const corePair=cor.pairs.find(p=>p.role==="core"),testPair=cor.pairs.find(p=>p.role==="tests");
need("one core guard span",corePair.steps.length===1&&corePair.steps[0].old==='    need(type(requests) is list and len(requests) <= 20,\n         "At most twenty exact optional origin bindings")\n');
need("legacy default branch exact",corePair.steps[0].new.includes('if profile is None:\n        need(type(requests) is list and len(requests) <= 20,\n             "At most twenty exact optional origin bindings")'));
for(const literal of ['set(profile) == {','"schema", "request_count", "request_identity"','type(profile["request_count"]) is int','profile["request_count"] == 24','type(requests) is list and len(requests) == 24','type(identity["bytes"]) is int','0 < identity["bytes"] <= MAX_MANIFEST_BYTES','L.canonical(L.ident(L.canonical(requests))) == L.canonical(identity)'])need("explicit24 guard:"+literal,corePair.steps[0].new.includes(literal));
need("single tests append all prior bytes literal",testPair.steps.length===1&&testPair.steps[0].old===""&&tests.slice(0,testPair.steps[0].offset_utf16)+tests.slice(testPair.steps[0].offset_utf16+testPair.steps[0].new.length)===tests100);
const oldNames=[...tests100.matchAll(/^    def (test\w+)\(/gm)].map(m=>m[1]),names=[...tests.matchAll(/^    def (test\w+)\(/gm)].map(m=>m[1]);
need("all100 literal methods and eight new",oldNames.length===100&&names.length===108&&new Set(names).size===108&&same(names.slice(0,100),oldNames));
need("test97 default21 refusal literal",tests.includes('self.refuses_origin(self.origin_fixture(21), "At most twenty")'));
const oldCoreFunctions=[...core20.matchAll(/^def (\w+)\(/gm)].map(m=>m[1]),newCoreFunctions=[...core.matchAll(/^def (\w+)\(/gm)].map(m=>m[1]);need("same complete core function domain",same(oldCoreFunctions,newCoreFunctions));
need("scope only selected origin function",corePair.steps[0].offset_utf16>core20.indexOf("def selected_origin_metadata(")&&corePair.steps[0].offset_utf16<core20.indexOf("def add_origin_metadata("));

const exactDependencies={
 "public_manifest_binding_cli.py":whole(oldRows,"literal/cli.py"),
 "public_generated_manifest_binding.py":whole(oldRows,"literal/generated.py"),
 "tools/maintenance_preservation_edits.py":whole(writerRows,"after/render.py"),
 "tools/maintenance_preservation_map.py":whole(writerRows,"after/stream.py"),
 "tools/maintenance_history_accounting.py":whole(writerRows,"after/accounting.py"),
 "tools/physical_migration.py":whole(oldRows,"literal/validator.py"),
 "tools/checkpoint_history.py":whole(oldRows,"literal/checkpoint_history.py"),
 "origin_predecessor_core.py":whole(oldRows,"history/core-compact.py")
};
need("map exact10 paths",map.file_count===10&&map.files.length===10&&same(map.files.map(f=>f.path),oldMap.files.map(f=>f.path)));
for(const row of map.files){const body=row.path==="public_manifest_rebind_core.py"?core:row.path==="test_public_manifest_rebinding.py"?tests:exactDependencies[row.path];need("whole current fixture:"+row.path,typeof body==="string"&&same(H.pin(body),row.identity)&&row.mode==="100644");}
need("map exact108 domain",map.expected_cases===108&&map.literal_predecessor_cases===100&&map.new_cases===8&&same(map.exact_case_methods,names)&&map.command[4]===oldMap.command[4].replace("suite.countTestCases()==100","suite.countTestCases()==108"));
need("map complete finite byte sum",map.total_bytes===map.files.reduce((n,r)=>n+r.identity.bytes,0)&&map.total_bytes===329845);
need("map remains unexecuted",map.actual_cases===null&&map.production_selection===null&&map.network===false&&map.original_requests===false&&map.native===false&&map.resources===oldMap.resources);
need("exact accepted writer source",same(map.compatibility_SOURCE,H.pin(R["writer-compatibility-SOURCE"]))&&same(map.compatibility_independent_decision,H.pin(R["evidence/compatibility-review.json"])));
need("exact compact canonical serializer",exactDependencies["tools/maintenance_preservation_edits.py"].includes("def canonical(value): return json.dumps(value,ensure_ascii=False,sort_keys=True,separators=(',',':'),allow_nan=False).encode()"));
need("CLI preserves complete selected context",exactDependencies["public_manifest_binding_cli.py"].includes('context = dict(plan["context"])')&&exactDependencies["public_manifest_binding_cli.py"].includes('context["target_commit"] = plan["target"]["commit"]'));
need("no new core import or runtime path",core.split("def need(")[0]===core20.split("def need(")[0]&&!corePair.steps[0].new.includes("subprocess")&&!corePair.steps[0].new.includes("import "));
need("literal production limits",core.includes("MAX_MANIFEST_BYTES = 100663296")&&core.includes('"Unchanged 96 MiB manifest limit"'));
const config=JSON.parse(whole(oldRows,"reference/maintenance-config.json"));
need("old actual route uses legacy259ae",config.control_pins["public_manifest_rebind_core.py"].git_blob==="259ae00101c6519a0151455272eef01ad2b8c8c2"&&config.commands[0].argv[4].includes("suite.countTestCases()==78"));
need("capacity lineage reference exact",same(measurement.reference_config,oldRows["reference/maintenance-config.json"].identity)&&same(measurement.legacy_control,config.control_pins["public_manifest_rebind_core.py"])&&same(measurement.current_compact_control,H.pin(core)));
need("no final map-fit claim",measurement.final_current_map_bytes===null&&measurement.actual_fit===null&&measurement.Root_actual_full_derive_required===true&&measurement.cap_increase===false&&measurement.broad_existing_row_rewrite===false&&measurement.unchanged_manifest_cap===100663296);
const framed=row=>"    {\n      "+JSON.stringify(row).slice(1,-1)+"\n    }";
let delta=0;need("four constructor rows only",measurement.four_new_origin_constructor_rows.length===4);
for(let i=0;i<4;i++){const b=proposal.bindings[20+i],r=measurement.four_new_origin_constructor_rows[i],plain={path:b.path,blob:b.identity.git_blob,mode:b.mode,reason:"Preserved public addition."},bound={...plain,bytes:b.identity.bytes,sha256:b.identity.sha256,reference_policy:"historical",immutable_evidence:true,post_baseline_origin:b.metadata_after.post_baseline_origin};
 need("complete compact plain row:"+i,r.before_complete_utf8===framed(plain)&&same(r.before,H.pin(framed(plain))));
 need("complete compact origin row:"+i,r.after_complete_utf8===framed(bound)&&same(r.after,H.pin(framed(bound))));
 need("exact metadata row delta:"+i,r.additional_metadata_bytes===r.after.bytes-r.before.bytes);
 delta+=r.additional_metadata_bytes;
}
need("exact1795 conditional metadata bytes",delta===1795&&measurement.four_new_origin_metadata_bytes===delta);
need("all unowned append rows retain compact path",core.includes("for path in unowned:")&&core.includes('appends["new_files"].append(row)')&&core.includes("after, inverse = splice_records(raw, replacements, appends, B, L)")&&core.includes("render_compact_row"));
need("all original owner and payload guards literal",core.includes('"Origin destination must be a unique fresh unowned addition"')&&core.includes('"Original source already has an existing owner"')&&core.includes('"Exact current origin destination tuple"')&&core.includes('"Whole origin bytes and SHA256"')&&core.includes('"Conflicting existing origin row field: " + field'));
for(const[needle,id]of [['CH.frozen_post_baseline_origins(root, document)',"real frozen reader"],['inverse(result["map"], result["map_evidence"])',"full inverse"],['self.origin_fixture(24), "At most twenty"',"default20 refusal"],['profile["request_count"] = 24.0',"Python float count refusal"],['requests[20], requests[23] = requests[23], requests[20]',"ordered request digest"],['for position in (20, 23):',"new owner positions"],['f["bodies"][request["path"]] += b"changed\\n"',"new payload refusal"],['"Duplicate original source owner"',"source owner refusal"],['with patch.object(C, "MAX_MANIFEST_BYTES", len(result["map"]) - 1):',"unchanged output cap refusal"]])need("owned fixture source:"+id,testPair.steps[0].new.includes(needle));
const clone=x=>JSON.parse(JSON.stringify(x));
const entryModel=(requests,p)=>{
 if(p===null)return Array.isArray(requests)&&requests.length<=20;
 if(!p||Array.isArray(p)||typeof p!=="object"||!same(Object.keys(p).sort(),["request_count","request_identity","schema"])||p.schema!=="p196.public-manifest.exact24-origins.v1"||typeof p.request_count!=="number"||!Number.isSafeInteger(p.request_count)||p.request_count!==24||!Array.isArray(requests)||requests.length!==24)return false;
 const d=p.request_identity;if(!d||Array.isArray(d)||typeof d!=="object"||!same(Object.keys(d).sort(),["bytes","git_blob","sha256"])||typeof d.bytes!=="number"||!Number.isSafeInteger(d.bytes)||d.bytes<=0||d.bytes>100663296||typeof d.git_blob!=="string"||!/^[0-9a-f]{40}$/.test(d.git_blob)||typeof d.sha256!=="string"||!/^[0-9a-f]{64}$/.test(d.sha256))return false;
 return same(H.pin(stable(requests)),d);
};
function model(name,requests,p,want){const actual=entryModel(requests,p);need("qualified entry model:"+name,actual===want);models.push({name,expected:want,actual,scope:"JS entry-scope model only. Python float-versus-integer distinctions and actual filesystem/payload execution remain owned Python fixtures, unrun here."});}
model("legacy empty",[],null,true);model("legacy20",requestRows.slice(0,20),null,true);model("legacy21",requestRows.slice(0,21),null,false);model("legacy24 remains refused",requestRows,null,false);model("exact24",requestRows,profile,true);
let p=clone(profile);p.schema+=".wrong";model("unknown schema",requestRows,p,false);
p=clone(profile);p.extra=24;model("extra profile field",requestRows,p,false);
p=clone(profile);p.request_count=true;model("boolean request count",requestRows,p,false);
model("count23",requestRows.slice(0,23),profile,false);model("count25",[...requestRows,requestRows[0]],profile,false);
p=clone(profile);p.request_identity.bytes=true;model("boolean byte size",requestRows,p,false);
p=clone(profile);p.request_identity.bytes+=0.5;model("noninteger byte size",requestRows,p,false);
p=clone(profile);p.request_identity.sha256="0".repeat(64);model("changed whole digest",requestRows,p,false);
p=clone(profile);p.request_identity.git_blob="g".repeat(40);model("nonhex digest",requestRows,p,false);
model("boolean profile",requestRows,false,false);model("empty profile",requestRows,{},false);
let requests=clone(requestRows);[requests[20],requests[23]]=[requests[23],requests[20]];model("changed list order",requests,profile,false);
requests=clone(requestRows);requests[23].post_baseline_origin.source_path+=".wrong";model("changed original path",requests,profile,false);
requests=requestRows.map(r=>Object.fromEntries(Object.entries(r).reverse()));model("canonical object key order",requests,profile,true);
return {schema:"p196.public-manifest.exact24-origin.replay.v1",status:"PASS_SOURCE_ONLY",source:H.pin(sourceRaw),conditions:checks.length,checks,proposal_conditions:generated.result.conditions,qualified_JS_entry_models:models,model_count:models.length,whole_pairs:4,spans:4,old_methods_literal:100,new_owned_methods:8,required_current_Python:108,actual_Python:null,current_original_membership:null,current_target_membership:null,current_Root_selection:null,final_map_bytes:null,unchanged_manifest_cap:100663296,conditional_new_four_metadata_bytes:1795,default_bound:20,explicit_profile_exact_count:24,qualification:"The optional24 entry profile is separate from the unchanged default20 contract. All subsequent current tuple, complete payload, original owner, compact-row and whole-map inverse guards remain literal. Exact current24 context is derived from the old20 proposal and four declared fixed51 owners; actual original/current membership and full derivation remain Root prerequisites."};
};