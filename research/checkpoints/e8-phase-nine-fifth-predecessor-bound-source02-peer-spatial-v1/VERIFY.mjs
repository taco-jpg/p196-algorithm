(function verifySourcePeer(C,V,H,G){
"use strict";
const out=[],eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),ck=(id,p,e={})=>out.push({id,pass:!!p,evidence:e}),j=r=>JSON.parse(C[r].text),t=r=>C[r].text;
const source=t("target_source"),old=t("failed_source"),A=j("SOURCE_API"),B=j("old_api"),D=j("DEPENDENCIES"),OD=j("old_dependencies"),I=j("EXACT_SOURCE_INVERSE"),M=j("EXACT_METADATA_INVERSES");
for(const [role,f]of Object.entries(C))ck("complete_body."+role,eq(G.textPin(f.text),f.pin),f.pin);
const own=[...source.matchAll(/^(private )?theorem ([A-Za-z0-9_]+)/gm)].map(m=>({name:m[2],private:!!m[1],start:m.index,header:source.slice(m.index,source.indexOf(":=",m.index)+2)}));
ck("own.exact_eight",own.length===8&&A.own_declarations.length===8);
ck("own.exact_order",eq(own.map(x=>x.name),A.own_declarations.map(x=>x.name)));
for(const q of A.own_declarations){const p=B.own_declarations.find(x=>x.name===q.name),ind=own.find(x=>x.name===q.name);
ck("header."+q.name,!!p&&q.header===p.header&&ind.header===q.header&&ind.private===q.private,{old_header:p.header_pin,current_header:q.header_pin});
ck("definition."+q.name,source.slice(q.start_utf16,q.end_utf16)===q.text&&eq(G.textPin(q.text),q.pin),q.pin);
ck("header_range."+q.name,q.header_start_utf16===q.start_utf16&&q.header_end_utf16===q.start_utf16+q.header.length&&q.header_end_utf16<=q.end_utf16&&source.slice(q.header_start_utf16,q.header_end_utf16)===q.header&&eq(G.textPin(q.header),q.header_pin));
}
ck("public.types_identical",eq(A.public_types,B.public_types)&&A.public_types.length===2,A.public_types);
for(const p of A.public_type_bindings){const q=A.own_declarations.find(x=>p.name.endsWith("."+x.name));ck("public.binding."+p.name,p.header===q.header&&p.start_utf16===q.start_utf16&&p.end_utf16===q.header_end_utf16&&p.declaration_end_utf16===q.end_utf16&&eq(p.source,A.source)&&eq(p.header_pin,q.header_pin));}
const last="returning_phase_nine_fifth_last_le_ten";ck("public.final_entire_proof_unchanged",A.own_declarations.find(x=>x.name===last).text===B.own_declarations.find(x=>x.name===last).text);
const commands=s=>s.split("\n").filter(l=>/^(import |open |namespace |end |set_option |#print axioms )/.test(l));
ck("commands.import_namespace_options_prints",eq(commands(old),commands(source)),commands(source));
ck("source.no_proof_bypass",!(/\b(sorry|admit|axiom|native_decide|implemented_by)\b/.test(source))&&!/^macro /m.test(source));
ck("inverse.exact_ten",I.groups.length===10);
let f=old,r=source,po=0,pn=0;
for(const q of I.groups){
ck("inverse.span."+q.name,q.old_start_utf16>=po&&q.new_start_utf16>=pn&&old.slice(q.old_start_utf16,q.old_end_utf16)===q.before&&source.slice(q.new_start_utf16,q.new_end_utf16)===q.after);
const a=B.own_declarations.find(x=>x.start_utf16<=q.old_start_utf16&&q.old_end_utf16<=x.end_utf16),b=A.own_declarations.find(x=>x.start_utf16<=q.new_start_utf16&&q.new_end_utf16<=x.end_utf16);
ck("inverse.proof_only."+q.name,!!a&&!!b&&a.name===b.name&&q.old_start_utf16>=a.start_utf16+a.header.length&&q.new_start_utf16>=b.header_end_utf16,{declaration:a?.name});
po=q.old_end_utf16;pn=q.new_end_utf16;
}
for(const q of [...I.groups].reverse()){f=f.slice(0,q.old_start_utf16)+q.after+f.slice(q.old_end_utf16);r=r.slice(0,q.new_start_utf16)+q.before+r.slice(q.new_end_utf16);}
ck("inverse.forward_all_bytes",f===source,G.textPin(f));ck("inverse.reverse_all_bytes",r===old,G.textPin(r));
for(const family of M.families){const a=family.role==="source_api"?B:OD,b=family.role==="source_api"?A:D,at=family.role==="source_api"?t("old_api"):t("old_dependencies"),bt=family.role==="source_api"?t("SOURCE_API"):t("DEPENDENCIES");
let fw={...a},rv={...b};for(const q of family.changed_roots){ck("metadata.before."+family.role+"."+q.key,Object.hasOwn(a,q.key)===q.before_present&&(!q.before_present||eq(a[q.key],q.before)));ck("metadata.after."+family.role+"."+q.key,Object.hasOwn(b,q.key)===q.after_present&&(!q.after_present||eq(b[q.key],q.after)));if(q.after_present)fw[q.key]=q.after;else delete fw[q.key];if(q.before_present)rv[q.key]=q.before;else delete rv[q.key];}
const serial=(o,order)=>JSON.stringify(Object.fromEntries(order.map(k=>[k,o[k]])),null,2)+"\n";ck("metadata.forward."+family.role,serial(fw,family.after_root_order)===bt);ck("metadata.reverse."+family.role,serial(rv,family.before_root_order)===at);}
ck("supplier.inventories_exact",eq(A.complete_supplier_source_files,B.complete_supplier_source_files)&&eq(A.complete_consumed_supplier_spans,B.complete_consumed_supplier_spans)&&A.complete_supplier_source_files.length===13&&A.complete_consumed_supplier_spans.length===53);
for(const s of A.complete_supplier_source_files){const b=C["supplier_"+s.role];ck("supplier.file."+s.role,eq(G.textPin(b.text),s.pin));ck("supplier.imports."+s.role,eq([...b.text.matchAll(/^import (\S+)/gm)].map(x=>x[1]),s.imports));}
for(const s of A.complete_consumed_supplier_spans){const b=C["supplier_"+s.role].text;ck("supplier.span."+s.role+"."+s.name,b.slice(s.start_utf16,s.end_utf16)===s.text&&eq(G.textPin(s.text),s.pin));ck("supplier.header."+s.role+"."+s.name,s.text.startsWith(s.header)&&s.header.length<=s.text.length);}
const map=j("context_input_map"),req=j("context_input_reused_required_document").records,receipt=j("context_input_receipt"),plan=j("context_input_plan"),records=D.complete_accepted_records;
ck("input.actual_624",Object.keys(map).length===624&&receipt.pairs===624&&plan.transport_artifact.accepted_pair_count===624);
ck("input.full_104",Object.keys(records).length===104&&eq(records,OD.complete_accepted_records)&&eq(records,req));
ck("input.no_union_or_pending",D.input_map_union===false&&D.canonical_new_map_created===false&&D.pending_provider_count===0&&D.pending_provider_modules.length===0&&D.new_native_acceptance===false);
ck("input.admission_exact",eq(D.accepted_input,OD.accepted_input)&&eq(D.accepted_input.map,C.context_input_map.pin)&&eq(D.accepted_input.receipt,C.context_input_receipt.pin)&&eq(D.accepted_input.plan,C.context_input_plan.pin));
const ia=j("context_InputAdmission"),ca=j("context_CarryAcceptance"),ta=j("context_TailAcceptance").sole_added_module,sa=j("source_admission"),pg=j("prior_genuine");
ck("authority.actual_input_admitted",ia.status==="ACCEPTED_DISTINCT_CARRY_DERIVED_TAIL624_FROM_EXACT_ORIGINAL_OUTPUT"&&ia.all_checks_pass===true&&ia.actual_input.pairs===624);
ck("authority.actual_input_pins",eq(ia.actual_input.map,C.context_input_map.pin)&&eq(ia.actual_input.receipt,C.context_input_receipt.pin)&&eq(ia.actual_input.plan,C.context_input_plan.pin));
ck("authority.Carry_source",ca.status==="ACCEPTED_EXACT_ONE_MODULE_SIX_ENDPOINT_PREFIX"&&eq(ca.accepted_source,C.supplier_Carry.pin)&&records[ca.accepted_module].source_sha256===ca.accepted_source.sha256);
ck("authority.Carry_object",records[ca.accepted_module].object_sha256===ca.accepted_object.sha256&&ia.added_module.object.sha256===ca.accepted_object.sha256);
ck("authority.Tail_source",ta.same_original_source_and_object===true&&eq(ta.source,C.supplier_Tail.pin)&&records[ta.module].source_sha256===ta.source.sha256);
ck("authority.Tail_object",records[ta.module].object_sha256===ta.object.sha256);
ck("authority.failed_source_admission",eq(sa.source,C.failed_source.pin)&&eq(sa.actual_input.map,C.context_input_map.pin)&&eq(sa.actual_input.receipt,C.context_input_receipt.pin)&&eq(sa.actual_input.plan,C.context_input_plan.pin));
ck("authority.historical_genuine",eq(pg.source,C.failed_source.pin)&&eq(pg.source_api,C.old_api.pin)&&eq(pg.source_packet,C.old_packet.pin)&&pg.compiled===false);
const seen=new Set();for(const m of D.topological_accepted_order){const rec=records[m];ck("record.exact."+m,eq(rec,map[m])&&eq(rec,req[m]));ck("record.closed."+m,rec.imports.every(x=>!Object.hasOwn(records,x)||seen.has(x)),rec.imports);seen.add(m);}
ck("records.topology_complete",seen.size===104&&D.topological_accepted_order.length===104);
for(const s of A.complete_supplier_source_files)ck("record.supplier."+s.role,records[s.module]?.source_sha256===s.pin.sha256);
ck("scope.only_accepted_Carry",eq(A.imports,["P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement"])&&!Object.hasOwn(map,A.module)&&!Object.hasOwn(records,A.module)&&D.separate_context_only.imported===false&&D.separate_context_only.required_by_new_source===false);
const raw=t("failed_raw").split("\n").map(l=>l.replace(/^\d{4}-\d\d-\d\dT[0-9:.]+Z /,""));
const marker=raw.findIndex(l=>l.includes('"display": "EXACT_COMPLETE_ORIGINAL_LOG_BYTES"'));const display=JSON.parse(raw[marker]);let start=marker+1;while(start<raw.length&&!raw[start].startsWith("/home/runner/"))start++;let end=start;while(end<raw.length&&!/^::\*{3}::$|^##\[endgroup\]/.test(raw[end]))end++;
let recovered=raw.slice(start,end).join("\n");if(!recovered.endsWith("\n"))recovered+="\n";
ck("diagnostic.complete_reconstruction",recovered===t("strict_log")&&eq(G.textPin(recovered),I.exact_strict_log),I.exact_strict_log);
ck("diagnostic.actual_failed_source",display.source_sha256===I.failed_source.sha256&&display.stage==="strict-build-0"&&display.exit_code===1&&display.wall_timeout===false&&display.displayed_bytes===18372&&display.recorded_log_sha256===I.exact_strict_log.sha256,display);
for(const l of[33,42,51,60,69,100,104,108,136,225])ck("diagnostic.error_site."+l,t("strict_log").includes(".lean:"+l+":"));
ck("diagnostic.no_acceptance",t("strict_log").includes("sorryAx")&&j("FAILURE_AND_REPAIR").strict_result.accepted_endpoints===0&&j("FAILURE_AND_REPAIR").new_native_acceptance===false);
for(const [i,next]of [[3,4],[2,3],[1,2],[0,1]])ck("scan.literal_"+i,source.includes("H "+i+"=(A "+i+"+H "+next+")/10 := hhigh "+i+" (by decide)"));
for(const snip of["(h4.symm.trans (step 4 (by decide) (by decide)))","(h3.symm.trans (step 3 (by decide) (by decide)))","(h2.symm.trans (step 2 (by decide) (by decide)))","(h1.symm.trans (step 1 (by decide) (by decide)))","z hp he high1bit inlet (hhigh 0 (by decide)) first"])ck("scan.same_witness."+snip,source.includes(snip)&&old.includes(snip));
ck("zero.actual_inlet_retained",source.includes("have low0 : L 0=0 := inlet.trans carryQuotient")&&source.includes("have zero (hp0 : p=0) : B 0=1"));
ck("actual.shared_witness",source.includes("existingPhaseElevenEdge k R hk h u")&&source.includes("let j := 3+(R 0).length")&&source.includes("let p := cell (Q 8) (j-1)")&&source.includes("let e := lowAt (Q 8) (rightFrameAt 8).lowIn (j-1)"));
const helper=A.complete_consumed_supplier_spans.find(x=>x.name==="right_cap_interior_step");ck("actual.interior_requires_strict_source",helper.header.includes("(hsource : j<Q.length)")&&helper.header.includes("(hpos : 0<j)"));
ck("actual.width_five_same_bulk",source.includes("rw [hwidth]\n      rfl")&&source.includes("unfold fifthLastLowAtNine\n    rw [hwidth]\n    rfl"));
const ev=A.complete_consumed_supplier_spans.find(x=>x.name==="even_edge_last_output"),f8=A.complete_consumed_supplier_spans.find(x=>x.name==="f8");
ck("actual.terminal_frame",ev.header.includes("(hlen : (word t++R).length=Z.length)")&&f8.text.includes("⟨1,0,0,[4],[7],[],true,true,[5],[8],[],true,true,[],[5]⟩"));
const relation=A.complete_consumed_supplier_spans.find(x=>x.name==="returning_phase_nine_fifth_last_late_twenty_relation");
ck("final.Carry_excludes_eleven",relation.header.includes("capCell k R 9 5≤9")&&relation.header.includes("capCell k R 9 5=15")&&relation.header.includes("capCell k R 9 5≤10")&&relation.header.includes("capCell k R 9 5=14"));
const math=[];
function test(lemma,args,antecedent,conclusion,derived={}){math.push({lemma,args,antecedent,conclusion,derived});ck("arithmetic."+lemma+"."+math.length,!antecedent||conclusion,{args,antecedent,derived});}
const q=x=>Math.floor(x/10),r10=x=>x%10;
for(let d=0;d<=18;d++)for(let l=0;l<2;l++){const e=q(d+l);test("terminal",[d,l,e],e+r10(d)===1,d===1||d===10);}
for(let p=0;p<=18;p++)for(let e=0;e<2;e++){
const l=q(p+e);for(const d of[1,10]){const h=q(d),v=r10(d+l)+r10(p+h);test("six_terminal",[d,p,e,l,h],v===6,p===5||p===14,{output:v});}
for(let r=0;r<2;r++)for(const x of[5,14]){const h=q(x+r),v=r10(x+l)+r10(p+h);test("ten_predecessor",[x,p,e,r,l,h],v===10,p===5||p===14,{output:v});test("six_predecessor",[x,p,e,r,l,h],v===6,p===1||p===10,{output:v});}
for(let r=0;r<2;r++)for(const z of[1,10]){const h=q(z+r),v=r10(z+l)+r10(p+h);test("fifth_bound",[z,p,e,r,l,h],true,v<=11,{output:v});}
}
for(let a=0;a<=18;a++)for(let next=0;next<2;next++)test("normalized_high_bound",[a,next],true,q(a+next)<=1);
for(const a of[1,10])for(let e=0;e<2;e++)for(let h1=0;h1<2;h1++){const l0=q(e),h0=q(a+h1);test("zero_predecessor",[a,e,h1,l0,h0],true,r10(a+l0)+r10(h0)===1);}
ck("math.exact_bounded_rows",math.length===616);
const whole=j("WHOLE"),packet=j("PACKET");
ck("candidate.fixed_parent",V.fresh.commit.sha===V.handoff.candidate.commit&&V.fresh.commit.tree.sha===V.handoff.candidate.tree&&V.fresh.commit.parents.length===1&&V.fresh.commit.parents[0].sha===V.handoff.candidate.sole_parent&&V.fresh.parent.tree.sha===V.handoff.candidate.parent_tree);
ck("candidate.packet_scope",packet.files.length===42&&whole.ordinary_additions.length===43&&eq(packet.files,whole.ordinary_additions.slice(0,42)));
ck("candidate.independent_tree",V.overlay.predicted.tree===V.handoff.candidate.tree&&V.overlay.predicted.nodes.length===20);
for(const n of V.overlay.predicted.nodes){const got=V.fresh.nodes.find(x=>x.path===n.path).metadata;ck("candidate.complete_node."+n.path,!got.truncated&&G.treeHash(got.tree)===n.new_tree&&eq(got.tree.map(({path,mode,type,sha})=>({path,mode,type,sha})),n.complete_entries));}
for(const e of whole.ordinary_additions){const row=V.overlay.paths.find(x=>x.path===e.path);ck("candidate.leaf."+e.path,!!row&&!row.missing&&row.entry.mode==="100644"&&row.entry.type==="blob"&&row.entry.sha===e.pin.git_blob&&row.entry.size===e.pin.bytes);}
const manifest=V.manifest,custody=V.custody;ck("custody.full_inventory",manifest.payloads.length===45&&manifest.payload_bytes===4917540&&eq(manifest.payloads,V.handoff.complete_source_unit));
for(const p of manifest.payloads){const f=C[p.role];ck("custody.payload."+p.role,!!f&&eq(G.textPin(f.text),p.pin));}
ck("custody.current",custody.candidate===V.handoff.candidate.commit&&custody.tree===V.handoff.candidate.tree&&eq(custody.source,V.handoff.source)&&eq(custody.manifest,V.handoff.manifest)&&custody.compiled===false);
const bad=out.filter(x=>!x.pass);return {schema:"e8-fifth-source02-spatial-genuine-checks-v1",status:bad.length?"BLOCKED":"PASS_SOURCE_REVIEW_UNCOMPILED",checks:out,check_count:out.length,passed:out.length-bad.length,failed:bad,arithmetic_rows:math,arithmetic_assignment_count:math.length,source_edited:false,compiler_invoked:false,new_acceptance:false};
})