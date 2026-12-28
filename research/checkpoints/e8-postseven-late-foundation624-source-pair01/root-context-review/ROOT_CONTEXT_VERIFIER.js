function reviewPostLateContext(B,H,G){
const I=B.I,checks=[],eq=(id,a,b)=>checks.push({id,pass:JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b))}),ck=(id,x)=>checks.push({id,pass:!!x});
for(const x of B.payloads)eq("full.custody."+x.role,G.textPin(x.text),x.pin);
eq("full.payload_count",B.payloads.length,51);eq("full.payload_bytes",B.payloads.reduce((n,x)=>n+x.pin.bytes,0),7047926);
eq("post.exact_previously_reviewed_source",I.postSource.pin,I.postReview.json.source);
eq("late.exact_normalized_source",I.lateSource.pin,I.normalizationReview.json.sources.find(x=>x.module===I.late.json.module).source);
eq("late.exact_original_genuine_source",I.lateBaseline.pin,I.lateReview.json.source);
eq("post.review.source_only",I.postReview.json.status,"PASS_SOURCE_API_PRIVATE_PROJECTION_SEMANTICS_AND_COMPLETE_GIT_READBACK_UNCOMPILED");
eq("post.prior_genuine_checks_reused",I.postReview.json.decision.check_count,1151);
const targets=[I.post,I.late],texts=[I.postSource.text,I.lateSource.text],old=[I.oldPost,I.oldLate];
eq("targets.ordered_imports",targets.map(x=>x.json.imports),[["P196.NeutralNineCap.EightBulkSevenEightPrefixExclusion"],["P196.NeutralNineCap.EightBulkPostSevenPrefixRestrictions"]]);
for(let i=0;i<2;i++){
const a=targets[i].json,s=texts[i];
eq(a.module+".all_declarations_unchanged",a.declarations,old[i].json.declarations);
eq(a.module+".public_definitions_unchanged",a.public_types,old[i].json.public_types);
ck(a.module+".no_sorry_admit_axiom",!/^\s*(?:axiom|constant)\s|\b(?:sorry|admit|native_decide)\b/m.test(s));
eq(a.module+".actual_import",s.split("\n").filter(x=>x.startsWith("import ")),a.imports.map(x=>"import "+x));
for(const d of a.public_types){eq(a.module+"."+d.name+".exact_source_header",s.slice(d.start_utf16,d.type_end_utf16),d.header);eq(a.module+"."+d.name+".full_source_body",s.slice(d.start_utf16,d.end_utf16),d.definition);ck(a.module+"."+d.name+".same_positive_return",d.header.includes("(k : Nat) (R : Nat → List Nat) (hk : 0<k)")&&d.header.includes("(h : EightBulkMass.ReturningRightCaps (304*k) R)"));}
}
const [p1,p2]=I.post.json.public_types,[l1,l2]=I.late.json.public_types;
for(const [label,t,w]of [["post-seven",p1,4],["post-fifteen",p2,4],["late-thirteen",l1,3],["late-eight",l2,4]])ck(label+".exact_width",t.header.includes("(hw : "+w+"≤(R 0).length)"));
for(const n of ["(ha : cell (fullRow k R 8) 8=7)","(hb : cell (fullRow k R 8) 9=17)","(hc : cell (fullRow k R 8) 10=18)","(hd : cell (fullRow k R 8) 11=18) : False"])ck("seven-seventeen."+n,p1.header.includes(n));
for(const d of [p2,l2]){ck(d.name+".leading_fifteen",d.header.includes("(ha : cell (fullRow k R 8) 8=15)"));ck(d.name+".second_six_or_sixteen",d.header.includes("(hb : cell (fullRow k R 8) 9=6 ∨ cell (fullRow k R 8) 9=16)"));ck(d.name+".eighteen_pair",d.header.includes("(hc : cell (fullRow k R 8) 10=18)")&&d.header.includes("(hd : cell (fullRow k R 8) 11=18)"));}
for(const needle of ["cell (fullRow k R 13) 8=3","cell (fullRow k R 13) 9=3 ∧ cell (fullRow k R 13) 10=9","cell (fullRow k R 13) 9=8 ∧ cell (fullRow k R 13) 10=11"])ck("late_thirteen."+needle,l1.header.includes(needle));
ck("late_eight.same_witness_post_call",l2.definition.includes("returning_phase_eight_fifteen_prefix_late_profile\n    k R hk h hw ha hb hc hd"));ck("late_eight.same_witness_elimination",l2.definition.includes("returning_phase_thirteen_two_fifteen_profiles_impossible k R hk h (by omega)"));
eq("foundation.accepted_source",I.foundation.json.source.git_blob,"f8af73c3e8079e9598df54c3ebe30c6f68d07569");eq("foundation.accepted_object",I.foundation.json.object.git_blob,"c702ca4a44db276ca5c88a1a427879eebfc25eba");eq("foundation.root",I.foundation.json.root_acceptance,I.acceptance.pin);
eq("foundation.role",I.foundation.json.current_role,"ACCEPTED_INPUT_ONLY");eq("foundation.no_compiles",I.foundation.json.proof_rebuilds,0);eq("foundation.no_replays",I.foundation.json.proof_replays,0);eq("foundation.no_guessed_runtime_record",I.foundation.json.runtime_map_record,null);
eq("original.failed_master",I.master.json.status,"failed");eq("original.exact_passed_prefix",I.master.json.completed_targets,[I.foundation.json.module]);eq("original.unaccepted_siblings",I.dependencies.json.original_failed_cohort.original_completed_targets||I.master.json.completed_targets,[I.foundation.json.module]);
const records=I.dependencies.json.original_required_records,graph=new Map();for(const[n,r]of Object.entries(records)){eq("required.actual623."+n,r,I.cropMap.json[n]);graph.set(n,r.imports.filter(x=>x.startsWith("P196.")));}
eq("required.original_count",graph.size,101);eq("actual_parent.count",Object.keys(I.cropMap.json).length,623);
for(const a of [I.foundation,I.post,I.late]){const module=a.json.module,source=I.sources.find(x=>x.pin.git_blob===a.json.source.git_blob);ck("direct.source.present."+module,source);const imports=source.text.split("\n").filter(x=>x.startsWith("import ")).flatMap(x=>x.slice(7).trim().split(/\s+/));graph.set(module,imports.filter(x=>x.startsWith("P196.")));}
const seen=new Set(),visiting=new Set(),order=[];function visit(n){if(seen.has(n))return;if(visiting.has(n)||!graph.has(n))throw Error("dependency "+n);visiting.add(n);for(const s of graph.get(n))visit(s);visiting.delete(n);seen.add(n);order.push(n);}visit(I.post.json.module);visit(I.late.json.module);
eq("logical.actual_source_import_closure",order,I.dependencies.json.topological_order);eq("logical.closure_count",order.length,104);eq("logical.accepted_count",I.dependencies.json.current_accepted_logical_suppliers,102);eq("logical.pending_count",I.dependencies.json.pending_targets,2);
for(const n of [I.foundation.json.module,I.post.json.module,I.late.json.module])eq("no.runtime.union."+n,Object.hasOwn(I.cropMap.json,n),false);
eq("no.companions",I.scope.json.companions_selected,[]);eq("scope.current_types_unchanged",I.scope.json.source_edits||0,0);
for(const [key,x]of [["scope",I.scope],["dependencies",I.dependencies],["pairAPI",I.pairAPI]])ck("null.runtime_slots."+key,Object.values(x.json.actual_successor).every(v=>v===null));
eq("metadata.inverse_family_count",I.inverse.json.families.length,3);eq("metadata.inverse_changes",I.inverse.json.families.map(x=>x.changes.length),[41,12,11]);
return{schema:"p196.e8.postseven-late.root-context-checks.v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_CONTEXT_UNCOMPILED":"FAIL",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,failures:checks.filter(x=>!x.pass),proofs_replayed:0,compiler_calls:0,original_requests:0};
}