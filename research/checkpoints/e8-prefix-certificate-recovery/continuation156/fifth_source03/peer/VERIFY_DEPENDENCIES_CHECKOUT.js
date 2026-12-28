function verifyFifth03DependenciesCheckout(T,B,I,V,H,G,manifest){
 const C=[],ok=(id,v,detail=null)=>{C.push({id,result:v?"PASS":"FAIL",detail});if(!v)throw Error(id);},eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),js=k=>JSON.parse(T[k]),pin=G.textPin;
 const plan=js("proof_plan"),outer=js("outer"),oldOuter=js("baseline_outer"),stat=js("static"),oldStat=js("baseline_static"),map=js("input_map"),records=js("input_dependencies"),deps=js("target_dependencies"),api=js("target_api"),target=plan.modules[I.ids.module],seen=new Set();
 function visit(n){if(seen.has(n))return;ok("closure.present."+n,Object.hasOwn(map,n));seen.add(n);for(const c of map[n].imports)if(c.startsWith("P196."))visit(c);}
 for(const n of target.imports)visit(n);
 ok("actual624_required104",Object.keys(map).length===624&&seen.size===104);
 ok("complete104.all_keys",eq([...seen].sort(),Object.keys(records.records).sort())&&eq([...seen].sort(),Object.keys(deps.complete_accepted_records).sort()));
 for(const n of [...seen].sort())ok("complete_record."+n,eq(map[n],records.records[n])&&eq(map[n],deps.complete_accepted_records[n]));
 ok("dependency_split102_1_1",records.original_record_count===102&&records.accepted_tail_count===1&&records.accepted_carry_count===1&&deps.original_record_count===102&&deps.pending_provider_count===0&&deps.input_map_union===false);
 ok("new_target_and_Sixth_not_input",!map[I.ids.module]&&!map["P196.NeutralNineCap.EightBulkPhaseNineSixthProfile"]&&!seen.has("P196.NeutralNineCap.EightBulkPhaseNineSixthProfile"));
 ok("required_staging_matches",eq([...seen].sort(),V.STAGING.required_project_dependency_names)&&V.STAGING.required_project_dependency_count===104&&eq(V.STAGING.same_cohort_imports,[])&&V.STAGING.per_source_project_dependency_counts[I.ids.module]===104);
 for(const[k,ref]of [["modules_sha256","input_map"],["intake_receipt_sha256","input_receipt"],["source_plan_sha256","input_plan"]])ok("admitted_input."+k,V.ACCEPTED[k]===pin(T[ref]).sha256);
 const root=js("input_root"),carry="P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement";
 ok("input_admission_authority",root.status==="ACCEPTED_DISTINCT_CARRY_DERIVED_TAIL624_FROM_EXACT_ORIGINAL_OUTPUT"&&root.actual_input.pairs===624&&root.added_module.module===carry&&root.excluded==="P196.NeutralNineCap.EightBulkPhaseNineSixthProfile");
 ok("input_admission_three_hashes",eq(root.actual_input.map,pin(T.input_map))&&eq(root.actual_input.receipt,pin(T.input_receipt))&&eq(root.actual_input.plan,pin(T.input_plan)));
 const suppliers={};for(const f of api.complete_supplier_source_files){const text=B[f.pin.git_blob];ok("supplier.full."+f.module,typeof text==="string"&&eq(pin(text),f.pin)&&map[f.module].source_sha256===f.pin.sha256);suppliers[f.module]=text;}
 ok("supplier_count13",Object.keys(suppliers).length===13&&api.complete_consumed_supplier_spans.length===53);
 for(const s of api.complete_consumed_supplier_spans)ok("supplier.span."+s.module+"."+s.name,typeof suppliers[s.module]==="string"&&suppliers[s.module].split(s.text).length===2);
 ok("c6b.current",V.INPUT_VALIDATOR_SHA==="e04b637797dbd19dab0936c3a60a38d44036d3205f280521a2873ea9c86b5858"&&V.NATIVE_RESULT_INTAKE.sha256===V.INPUT_VALIDATOR_SHA&&V.NATIVE_RESULT_INTAKE.bytes===90387);
 ok("c458.history_required",V.SOURCE_CONTROL_BINDINGS.some(x=>x.path.endsWith("intake_after_scalar_moving622_c458_history.py")&&x.sha256==="54798043c8c6743f44e7556f093414652963230fcf2fb361bf99d61c6c627e26"&&x.bytes===78898));
 ok("eight_source_controls_unchanged",V.SOURCE_CONTROL_BINDINGS.length===8&&eq(outer.staging.source_control_bindings,oldOuter.staging.source_control_bindings)&&eq(outer.staging.source_control_bindings,V.SOURCE_CONTROL_BINDINGS));
 const original=js("original_localcolumns_plan");ok("original_counts",original.evidence.length===465&&original.support_files.length===21&&plan.evidence.length===486&&plan.support_files.length===29);
 for(let i=0;i<465;i++)ok("original.evidence."+i,eq(original.evidence[i],plan.evidence[i]));
 for(let i=0;i<21;i++)ok("original.support."+i,eq(original.support_files[i],plan.support_files[i]));
 ok("writes23data31total",V.STAGING.evidence_copies.length===18&&V.STAGING.actual_metadata.length===3&&V.STAGING.fresh_write_count===31&&V.BUNDLE_BINDINGS.length===20&&stat.bundle_files.length===20&&stat.bundle_file_count===20);
 ok("accepted_replays_excluded",plan.source_restoration_policy.no_accepted_pair_recompiled_or_replayed===true&&plan.scope.accepted_sources_recompiled===false&&plan.scope.accepted_sources_replayed===false&&plan.source_restoration_policy.no_union_with_Core624_Crop623_Native9625_or_other_input===true);
 const ps=T.workflow.split("\n").filter(x=>/^            \//.test(x)).map(x=>x.trim().slice(1)),expected=new Set([I.ids.workflow,I.ids.CI+"/hosted_primitive_two_prepare.py",I.ids.CI+"/plan.json",I.ids.CI+"/STATIC_FILES.json",V.SOURCE_BINDING.bundle.path,V.ORIGINAL_INTAKE.plan.path]);
 ok("129_sparse_selectors",ps.length===129&&new Set(ps).size===129&&eq(ps,I.checkout_paths));
 for(const x of Object.values(V.HELPERS))expected.add(x.path);
 for(const x of V.SOURCE_CONTROL_BINDINGS)expected.add(x.control_path);
 let bytes=0;for(const x of stat.bundle_files){const path=I.ids.CP+"/"+x.path;expected.add(path);const leaf=I.runtime_leaves[path],body=B[leaf.sha];ok("bundle.body."+x.path,typeof body==="string"&&pin(body).sha256===x.sha256&&pin(body).bytes===x.bytes);bytes+=x.bytes;}
 ok("bundle_total",bytes===stat.bundle_bytes&&stat.input_checkpoint_prefix===I.ids.CP);
 for(const x of stat.maintenance_files){expected.add(I.ids.CI+"/"+x.path);ok("maintenance.unchanged."+x.path,eq(x,oldStat.maintenance_files.find(y=>y.path===x.path)));}
 for(const f of I.inherited_ordinary_files)if(f.path.includes("/static/maintenance/"))expected.add(f.path);
 for(const[k,a]of Object.entries(V.ARTIFACTS)){expected.add(a.parts_manifest.path);const leaf=I.runtime_leaves[a.parts_manifest.path],text=B[leaf.sha],m=JSON.parse(text);ok("parts_manifest."+k,pin(text).sha256===a.parts_manifest.sha256&&pin(text).bytes===a.parts_manifest.bytes);let bytes=0;ok("parts_count."+k,m.parts.length===(k==="base"?13:68));for(let i=0;i<m.parts.length;i++){const p=m.parts[i],path=k==="base"?a.parts_manifest.path.slice(0,a.parts_manifest.path.lastIndexOf("/")+1)+p.path:p.path;expected.add(path);ok("parts.bounds."+k+"."+i,p.bytes>0&&p.bytes<=4194304&&(k==="base"?p.index===i:p.offset===bytes));if(k==="delta")ok("parts.git."+i,I.runtime_leaves[path].sha===p.git_blob_sha);bytes+=p.bytes;}ok("parts_total."+k,bytes===a.archive.bytes&&(k==="base"?m.archive_sha256:m.original_member_sha256)===a.archive.sha256);}
 ok("independently_derived129_checkout",eq([...expected].sort(),[...ps].sort()));
 ok("four_preserved_historical_maintenance",I.inherited_ordinary_files.filter(f=>f.path.includes("/static/maintenance/")).length===4);
 for(const path of ps){const l=I.runtime_leaves[path];ok("runtime_leaf."+path,l?.type==="blob"&&l.mode==="100644"&&Number.isInteger(l.size)&&l.size>=0);}
 for(const p of [...manifest.primary_payloads,...manifest.inherited_ordinary_inputs])ok("full_payload."+p.path,typeof B[p.pin.git_blob]==="string"&&eq(pin(B[p.pin.git_blob]),p.pin));
 return{schema:"p196.fifth03-prepare-independent-dependency-checkout-checks.v1",status:"PASS",check_count:C.length,checks:C,derived_checkout:[...expected].sort(),required_names:[...seen].sort(),opaque_body_reads:0,original_requests:0};
}
