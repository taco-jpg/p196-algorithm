function check296(load,H,D){
 const rows=[],ck=(name,pass,detail=null)=>rows.push({name,pass:!!pass,detail}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const m=load("owner296:metadata"),c=m.config,P=m.plan.json,M=m.manifest.json,T=load("owner296:template").json,OP=load("source294:engine598_selected_plan").json,OM=load("source294:engine598_manifest").json,A=load("source296:donor598_addon").json;
 const R=load("owner296:runner").text,W=load("owner296:workflow").text,BR=load("source294:engine598_runner").text,BW=load("source294:engine598_workflow").text;
 const block=(s,a,b)=>{const i=s.indexOf(a),j=s.indexOf(b,i+a.length);if(i<0||j<0)throw Error("Block "+a);return s.slice(i,j);};
 for(const k of ["runner","workflow","guard","template","plan","manifest","installation","delta"]){const e=load("owner296:"+k);ck("exact_current_pin_"+k,eq(H.fingerprint(e.text),e.pin));}
 const target=JSON.parse(JSON.parse(R.match(/^TARGETS = json\.loads\((.*)\)$/m)[1]))[0];
 ck("whole_target_assignment",eq(target,m.target));
 for(const[k,key]of[["source","source296:source"],["audit","source296:audit"]]){const e=load(key);ck(k+"_exact_raw_identity",eq(target[k+"_pin"],[e.pin.bytes,e.pin.sha256])&&target[k+"_git_sha1"]===e.pin.git_blob_sha1);ck(k+"_commands",eq(target[k+"_commands"],e.text.split("\n").filter(x=>x.startsWith("#"))));ck(k+"_imports",eq(target[k+"_imports"],[...e.text.matchAll(/^import ([A-Za-z0-9_.]+)$/gm)].map(x=>x[1])));}
 ck("four_outputs_each_two_literals",target.source_queries.length===4&&target.audit_queries.length===4&&target.literal_declarations===2);
 ck("source_peer52_12_reused",target.source_review_blob===load("source296:peer").pin.git_blob_sha1&&eq(load("source296:peer").json.source,load("source296:source").pin)&&load("source296:peer").json.current_review.comparisons===52);
 ck("125_literal_provider_rows",eq(M.rows.slice(0,125),OM.rows));
 ck("125_literal_provider_records",Object.keys(OP.providers).every(k=>eq(P.providers[k],OP.providers[k]))&&Object.keys(P.providers).length===126);
 ck("86_literal_physical_aliases",eq(M.physical_git_inputs.slice(0,86),OM.physical_git_inputs));
 ck("125_literal_restoration_order",eq(M.topological_order.slice(0,125),OM.topological_order));
 ck("one_actual598_addition",M.rows.length===126&&M.rows.at(-1).module===A.identity.module&&P.graph[c.module][0]===A.identity.module);
 const last=M.rows.at(-1),ad=load("source294:accepted598_admission").json;
 ck("donor_exact_raw_triples",last.raw_source.git_blob===ad.source.git_blob_sha1&&last.raw_source.sha256===ad.source.sha256&&last.raw_source.bytes===ad.source.bytes&&last.raw_object.git_blob===A.identity.git_blob_sha1&&last.raw_object.bytes===A.identity.bytes&&last.raw_object.sha256===A.identity.sha256);
 ck("donor_original_four_gate_authority",A.identity.root_admission.git_blob_sha1===load("source294:accepted598_admission").pin.git_blob_sha1&&ad.native.four_stages.length===4);
 ck("donor_imports_and_all7_parts",eq(last.imports,A.accepted_imports[c.donor])&&last.object_transport.physical.length===7&&A.carrier.parts.every((p,i)=>eq(last.object_transport.physical[i],{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob_sha1})));
 ck("eight_fixed_published_origins",Object.keys(c.physicalOrigins).length===8&&A.carrier.parts.every(p=>eq(c.physicalOrigins[p.git_blob_sha1],{commit:p.commit,path:p.path})));
 ck("94_unique_physical_pins",M.physical_git_inputs.length===94&&new Set(M.physical_git_inputs.map(x=>x.pin.git_blob)).size===94);
 ck("derived_source_object_totals",M.rows.reduce((n,r)=>n+r.raw_source.bytes,0)===1568753&&M.rows.reduce((n,r)=>n+r.raw_object.bytes,0)===103488528&&M.raw_totals.provider_sources===1568753&&M.raw_totals.provider_objects===103488528);
 ck("archive_exact_unchanged",eq(M.archives,OM.archives)&&M.archives.original334_actions.bytes===472674181);
 ck("derived83_archive43_physical_categories",M.rows.filter(x=>x.object_transport.kind==="actions_artifact_member").length===83&&M.rows.filter(x=>x.object_transport.kind==="historical_encoded_object").length===43&&M.categories.historical_physical_carriers===43);
 const pos=Object.fromEntries(P.topological_order.map((x,i)=>[x,i]));ck("127_topological_nodes",P.topological_order.length===127&&Object.keys(P.graph).length===127&&new Set(P.topological_order).size===127&&Object.entries(P.graph).every(([x,ds])=>ds.every(d=>["Std","Lean.PrivateName"].includes(d)||pos[d]<pos[x])));
 const seen=new Set(),ext=new Set();function visit(x){if(["Std","Lean.PrivateName"].includes(x)){ext.add(x);return;}if(seen.has(x))return;seen.add(x);P.graph[x].forEach(visit);}visit(c.module);
 ck("minimal126_reachable_providers",seen.size===127&&Object.keys(P.graph).every(x=>seen.has(x))&&eq([...ext].sort(),["Lean.PrivateName","Std"]));
 ck("runner_selected_provider_set",eq(JSON.parse(R.match(/^SELECTED_PROVIDERS = (.*)$/m)[1]),M.topological_order));
 ck("plan_target_and_restoration_order",P.target.source.git_blob===target.source_git_sha1&&P.target.audit.git_blob===target.audit_git_sha1&&eq(M.topological_order,P.topological_order.filter(x=>x!==c.module)));
 for(const[n,a,b]of[["runtime_limits","STANDARD_PINS =","class VerificationError"],["stage","    def stage(","    def fetch_source("],["native_environment","    def native_environment(","    def stage("],["archive_transport","    def original_actions_archive(","    def zip_member("],["zip_member","    def zip_member(","    def accepted_zip("],["ordinary_download","    def download(","    def native_environment("],["query_parser","def parse_queries(","class Run:"],["failure_visibility","def emit_leaf_failure_excerpt(","def emit_public_admitted_evidence("]])ck(n+"_byte_exact",block(R,a,b)===block(BR,a,b));
 const expectedGuard=block(BR,"def validate_owner_authorization(","def validate_activation(").replace("/.github/workflows/p196-owner-direct196-original598.yml@refs/heads/main","/"+c.workflow_path+"@refs/heads/main").replace(load("owner_auth_transport:preimage").text,load("owner_auth_transport:replacement").text);
 ck("authority_complement_exact",block(R,"def validate_owner_authorization(","def validate_activation(")===expectedGuard);
 ck("shared_auth_helper_exact",R.includes(load("owner_auth_transport:replacement").text)&&R.includes("authority_deadline = time.monotonic() + 80"));
 ck("optional_imported_authority_fields_retained",R.includes('if "imported_axiom_pin" in target:\n        contract["imported_axiom_pin"] = target["imported_axiom_pin"]\n        contract["imported_axiom_git_sha1"] = target["imported_axiom_git_sha1"]'));
 const ex=block(R,"    def execute(","    def finalize("),exp=block(R,"def emit_public_admitted_evidence(","def main(");
 ck("three_gates_exact",eq(T.required_leaf_actions,["compile","default_replay","full_literal_audit"])&&eq(target.required_leaf_stage_order,T.required_leaf_actions)&&!ex.includes("imported_axiom")&&ex.indexOf('"_compile"')<ex.indexOf('"_default_same_object_replay"')&&ex.indexOf('"_default_same_object_replay"')<ex.indexOf('"_full_literal_audit"'));
 ck("public_export_all_three_only",!exp.includes("imported_axiom")&&exp.includes('"compile", "compile", "PASS_ALL_ORDERED_QUERIES"')&&exp.includes('"default_same_object_replay", "default_replay", "NOT_EVALUATED"')&&exp.includes('"full_literal_audit", "full_literal_audit", "PASS_ALL_ORDERED_QUERIES"'));
 ck("existing_alias_root_retained",R.includes('PROVIDER_PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/original598-hosted-disabled-adapter"'));
 ck("exact_8_donor_route_constant",eq(JSON.parse(JSON.parse(R.match(/^ROOT_ADMITTED_INPUTS = json\.loads\((.*)\)$/m)[1])),c.physicalOrigins));
 ck("strict_base64_donor_extension",R.includes('"P196.Actual196TwoFourteenOuterOneZeroFixedSourceNext",\n                "P196.Direct196Nongrowth.Earlier000FiveNineEightFlatPredecessor"),')&&R.includes("base64.b64decode(encoded, validate=True)"));
 ck("readonly_workflow_tokens",W.includes("permissions:\n  actions: read\n  contents: read")&&W.includes("B3410_ACTIONS_TOKEN: $"+"{{ secrets.GITHUB_TOKEN }}")&&W.includes("P196_AUTHORITY_TOKEN: $"+"{{ secrets.GITHUB_TOKEN }}"));
 ck("workflow_claim_scope",W.includes("- "+T.activation_path)&&T.claim_path==="research/checkpoints/owner-native-verification/claims/"+target.source_pin[1]+".json");
 ck("workflow_self_runner_plan_pins",W.includes('workflow=fetch("'+c.workflow_path+'",100000)')&&W.split(load("owner296:runner").pin.sha256).length-1===2&&W.includes(m.plan.pin.sha256)&&W.includes("len(custody)=="+m.plan.pin.bytes));
 ck("workflow_limits_and_global_concurrency",W.includes("group: p196-owner-native-verification-v1\n  cancel-in-progress: false")&&W.includes("timeout-minutes: 14")&&W.includes("timeout-minutes: 13")&&W.includes("started+120*10**9"));
 ck("disabled_fresh_authority_null",T.enabled===false&&["activation_id","approved_preparation_commit","current_control_review_pin","owner_authorization","legacy_preflight","current_consumed_source_record","current_owner_activation","operative_ledger","current_root_ledger","current_genuine_control_review","physical_installation","deduplication"].every(k=>T[k]===null));
 ck("template_current_pins",T.approved_runner_sha256===load("owner296:runner").pin.sha256&&T.approved_workflow_sha256===load("owner296:workflow").pin.sha256&&eq(T.current_source_review_pin,[load("source296:peer").pin.bytes,load("source296:peer").pin.sha256]));
 ck("new_source_cost_history_separate",T.prior_accounting.selected_target_module===c.module&&T.prior_accounting.selected_target_status==="UNENTERED"&&T.prior_accounting.selected_known_lower_bound_seconds==="0"&&T.prior_accounting.historical_evidence[0].selected598_known_lower_bound_seconds==="108.887558442"&&T.prior_accounting.all_research_seconds===null);
 for(const [k,before,after]of[["runner",BR,R],["workflow",BW,W]]){ck(k+"_whole_forward",D.applyTextGroups(before,load("owner296:"+k+"_groups"))===after);ck(k+"_whole_inverse",D.applyTextGroups(after,load("owner296:"+k+"_groups"),true)===before);}
 const delta=load("owner296:delta").json;
 for(const[k,b,a]of[["template",load("source294:engine598_template"),load("owner296:template")],["selected_plan",load("source294:engine598_selected_plan"),m.plan],["closed_manifest",load("source294:engine598_manifest"),m.manifest]]){
  const d=delta.metadata[k],f=D.applyJsonDelta(b.json,d.forward,d.forward_orders),i=D.applyJsonDelta(a.json,d.inverse,d.inverse_orders);
  ck(k+"_whole_forward",JSON.stringify(f,null,2)+"\n"===a.text);ck(k+"_whole_inverse",JSON.stringify(i,null,2)+"\n"===b.text);
 }
 return {schema:"p196-owner296-current-author-static-comparisons-v1",status:rows.every(x=>x.pass)?"PASS":"FAIL",comparisons:rows.length,failed:rows.filter(x=>!x.pass),checks:rows,execution:{python:0,lean:0,providers:0,decodes:0,archive_downloads:0,old_suites:0,ref_or_claim_actions:0}};
}