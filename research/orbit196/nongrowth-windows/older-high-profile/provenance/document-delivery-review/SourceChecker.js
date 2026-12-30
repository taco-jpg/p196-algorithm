function reviewOlderHighInlineRootSource(I,U) {
 "use strict";
 const checks=[],req=(p,s)=>{checks.push({label:s,pass:!!p});if(!p)throw Error("OlderHigh independent source: "+s);};
 const id=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
 const norm=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),eq=(a,b)=>same(norm(a),norm(b)),clone=x=>JSON.parse(JSON.stringify(x));
 function whole(w,n){req(w&&typeof w.body==="string","complete "+n);req(eq(id(w.body),w.record),"identity "+n);return w.body;}
 function block(s,n){const a=s.indexOf("def "+n+"(");req(a>=0,"function "+n);const t=s.slice(a),m=/\n(?:def |class )/.exec(t);return m?t.slice(0,m.index+1):t;}
 req(I.schema==="p196-older-high-root-document-independent-source-input-v1","input schema");
 const B=JSON.parse(whole(I.baseline_input,"baseline input")),C=JSON.parse(whole(B.construction_input,"original construction"));
 const BI=JSON.parse(whole(I.baseline_index,"baseline index")),BR=JSON.parse(whole(I.baseline_review,"baseline review")),BC=JSON.parse(whole(I.baseline_checks,"saved282"));
 const FI=JSON.parse(whole(I.final_author_index,"final author index")),FR=JSON.parse(whole(I.final_author_review,"final author review")),FC=JSON.parse(whole(I.final_author_checks,"saved125"));
 const finding=JSON.parse(whole(I.availability_finding,"availability finding")),objection=JSON.parse(whole(I.numeric_objection,"numeric objection"));
 const oldInv=JSON.parse(whole(B.full_inverse,"old11 inverse")),inv=JSON.parse(whole(I.full_inverse,"complete17 inverse")),delta=JSON.parse(whole(I.numeric_inverse,"numeric6 inverse"));
 whole(B.builder,"historical builder");whole(I.utility,"utility");
 const S=I.selected;
 for(const [k,w]of Object.entries(S))whole(w,"selected "+k);
 for(const [k,w]of Object.entries(C))if(w&&typeof w.body==="string")whole(w,"original "+k);
 for(const [k,w]of Object.entries(B.selected))whole(w,"intermediate "+k);
 const pins={controller:"2c883b7acc13d7d27006a42bc92b2ef81b60f56b",spec:"dc0db8244c75f69925eca7dbc6ccc1b0e8034561",workflow:"8670aeb7ac83aa952f07bd0ce221e6a73e0595e1",inactive:"6c791029ba14c169072a73d43049864badcf6b01"};
 for(const [k,sha]of Object.entries(pins))req(S[k].record.computed_git_blob===sha&&eq(FI.selected[k],S[k].record),"exact final pin "+k);
 req(S.spec.body===C.spec.body&&S.clearance_template.body===C.clearance_template.body,"spec and clearance template literal");
 for(const [v,n]of [[BC,282],[FC,125]])req(v.check_count===n&&v.checks.length===n&&v.checks.every(x=>x.pass===true),"saved author"+n+" pass reused");
 req(eq(BI.checks,I.baseline_checks.record)&&eq(BR.source_gate.result,I.baseline_checks.record),"baseline author evidence join");
 req(eq(FI.checks,I.final_author_checks.record)&&eq(FR.source_gate.checks,I.final_author_checks.record),"final author evidence join");
 req(eq(FI.full_inverse,I.full_inverse.record)&&eq(FI.delta,I.numeric_inverse.record),"final author inverse join");
 req(BR.authorship.author==="zero_gap_review"&&FR.authorship.includes("independent review is external"),"independent authorship boundary");
 req(finding.status==="CONFIRMED_SOURCE_AVAILABILITY_BLOCKER_WITH_EXPLICIT_INACTIVE_SOURCE_CORRECTION"&&BI.historical_qualification.includes("withdrawn"),"old availability applicability withdrawn");
 req(objection.observed.numeric_parser_hooks_present===false&&objection.observed.whole_identity_before_JSON_present===true,"numeric objection preserved");
 const roles=["controller","workflow","inactive","approval_template","contract","recipe"];
 for(const v of [oldInv,inv,delta])req(same(v.pairs.map(p=>p.role),roles),"six inverse roles");
 req(Object.keys(inv.pool).length===23,"23 complete pool bodies");
 for(const [sha,w]of Object.entries(inv.pool)){whole(w,"pool "+sha);req(w.record.computed_git_blob===sha,"pool key "+sha);}
 let stages=0,oldStages=0,newStages=0;
 for(const role of roles){
   const p=inv.pairs.find(x=>x.role===role),o=oldInv.pairs.find(x=>x.role===role),d=delta.pairs.find(x=>x.role===role);
   req(eq(p.before_record,C[role].record)&&eq(p.after_record,S[role].record),"pair endpoints "+role);
   req(eq(o.before_record,C[role].record)&&eq(o.after_record,B.selected[role].record),"old endpoints "+role);
   req(eq(d.before_record,B.selected[role].record)&&eq(d.after_record,S[role].record),"numeric endpoints "+role);
   req(same(p.steps,[...o.steps,...d.steps]),"exact old and new composition "+role);
   oldStages+=o.steps.length;newStages+=d.steps.length;
   let body=C[role].body;
   for(const [j,s]of p.steps.entries()){
     req(eq(id(body),s.before_record),"forward before "+role+"/"+j);
     req(body.slice(s.offset,s.offset+s.removed.length)===s.removed,"removed span "+role+"/"+j);
     req(U.utf8Encode(body.slice(0,s.offset),U.LIMITS.logical_record_bytes).length===s.utf8_offset,"UTF8 offset "+role+"/"+j);
     body=body.slice(0,s.offset)+s.inserted+body.slice(s.offset+s.removed.length);
     req(eq(id(body),s.after_record),"forward after "+role+"/"+j);
     req(inv.pool[s.after_record.computed_git_blob].body===body,"whole intermediate "+role+"/"+j);stages++;
   }
   req(body===S[role].body,"whole selected "+role);
   for(let j=p.steps.length-1;j>=0;j--){const s=p.steps[j];req(body.slice(s.offset,s.offset+s.inserted.length)===s.inserted,"reverse span "+role+"/"+j);body=body.slice(0,s.offset)+s.removed+body.slice(s.offset+s.inserted.length);req(eq(id(body),s.before_record),"reverse identity "+role+"/"+j);}
   req(body===C[role].body,"whole original restored "+role);
 }
 req(oldStages===11&&newStages===6&&stages===17,"complete six pairs17 stages17 positions");
 for(const v of [oldInv,delta])for(const [sha,w]of Object.entries(v.pool))req(inv.pool[sha]&&same(inv.pool[sha],w),"all retained pool bytes "+sha);
 const before=C.controller.body,mid=B.selected.controller.body,after=S.controller.body,prefix="class OlderHighOriginalData(";
 req(before.slice(before.indexOf(prefix))===after.slice(after.indexOf(prefix)),"whole acquisition authentication export collection main suffix unchanged");
 for(const n of ["verified_module","complete_record","original_json","saved_source","load_spec","validate_authorities"])req(block(before,n)===block(after,n),"literal historical function "+n);
 req(block(mid,"source_preflight")===block(after,"source_preflight"),"numeric amendment leaves preflight literal");
 const root=block(after,"root_document"),oldRoot=block(mid,"root_document");
 req(mid.replace(oldRoot,root)===after,"numeric amendment only root_document");
 const oldReturn="    return original_json(raw,label),record\n\n";
 const strictTail=[
 '    def unique(pairs):','        value = {}','        for key,item in pairs:',
 '            require(key not in value,"Duplicate key in inline Root "+label)','            value[key] = item','        return value',
 '    def exact_integer(token):','        require(len(token) <= 17 and re.fullmatch(r"(?:0|-?[1-9][0-9]*)",token),',
 '                "Noncanonical integer in inline Root "+label)','        value = int(token)',
 '        require(abs(value) <= 9007199254740991,"Unsafe integer in inline Root "+label)','        return value',
 '    def reject_numeric(token):','        raise RuntimeError("Fractional, exponent or non-finite number in inline Root "+label)',
 '    value = json.loads(raw.decode("utf-8",errors="strict"),object_pairs_hook=unique,',
 '                       parse_int=exact_integer,parse_float=reject_numeric,parse_constant=reject_numeric)',
 '    require(type(value) is dict,"Expected inline Root object: "+label)','    return value,record','',''].join("\n");
 req(oldRoot.includes(oldReturn)&&oldRoot.replace(oldReturn,strictTail)===root,"complete exact strict parser replacement");
 for(const t of ['0 < len(encoded) <= 21848','encoded.isascii()','base64.b64decode(encoded,validate=True)','0 < len(raw) <= 16384','base64.b64encode(raw).decode("ascii") == encoded','record = identity(raw)','record["computed_git_blob"] == pin'])req(root.includes(t),"bounded original check "+t);
 req(root.indexOf('record["computed_git_blob"] == pin')<root.indexOf("value = json.loads"),"identity before parse");
 req(root.indexOf("require(len(token) <= 17")<root.indexOf("value = int(token)"),"integer length before conversion");
 req(root.includes("parse_int=exact_integer,parse_float=reject_numeric,parse_constant=reject_numeric"),"all numeric forms explicitly routed");
 req(root.includes("object_pairs_hook=unique")&&root.includes("key not in value"),"duplicate keys rejected at all levels");
 req(root.includes('raw.decode("utf-8",errors="strict")'),"strict UTF8");
 req(!root.includes("h.git(")&&!root.includes("urlopen")&&!root.includes("subprocess")&&!root.includes("requests."),"no Root-document network process or loose Git fallback");
 req(Math.ceil(16384/3)*4===21848,"base64 exact finite capacity");
 const spec=JSON.parse(S.spec.body),act=JSON.parse(S.inactive.body),approval=JSON.parse(S.approval_template.body);
 req(spec.source_file_count===9&&spec.source_files.length===9&&spec.source_preflight_count===12&&spec.source_runtime_file_count===13,"9 supplied12 preflight13 runtime");
 req(new Set(spec.source_files.map(r=>r.path)).size===9&&spec.source_files.every(r=>r.path.startsWith(spec.workflow.packet_directory+"/")),"exact nine unique source paths");
 for(const [k,r]of Object.entries(inv.unchanged))req(eq(r,C[k].record),"unchanged identity "+k);
 req(spec.project_files===2&&spec.expected_raw_files===3&&spec.whole_wrapper_copies===1,"two original payloads three raw files one wrapper");
 for(const k of ["native_processes","runtime_installations","project_object_rebuilds","physical_inner_archive_copies"])req(spec[k]===0,"zero "+k);
 req(spec.ilean_synthesized===false,"no ilean synthesis");
 req(spec.target.source.computed_git_blob==="5ece5e18fa0915dd847742c3da3a0b09e4c48e0a"&&spec.target.object.computed_git_blob==="7e968c811e683c33ea26a4c5d7c9d07e1a401acb","fixed original admitted pair");
 req(spec.target.source.bytes===8444&&spec.target.object.bytes===1197056,"fixed pair sizes");
 req(spec.parent.artifact.id===18004760272&&spec.parent.artifact.bytes===634719345,"fixed sole wrapper");
 req(spec.limits.address_space_bytes===2147483648&&spec.limits.collection_total_bytes===1073741824&&spec.limits.prepare_wall_seconds===1800&&spec.limits.download_wall_seconds===600,"unchanged finite resource caps");
 req(spec.raw_export.raw_export_max_files===3&&spec.raw_export.raw_export_chunk_bytes===12288&&spec.raw_export.console_max_bytes===2097152&&spec.raw_export.aggregate_raw_bytes===1336572,"unchanged bounded three-file export");
 req(act.state==="INACTIVE_SOURCE_ONLY"&&act.base_commit===null&&act.root_host_review===null&&act.fresh_carrier_clearance===null&&act.root_document_bodies===null,"inactive authority fields NULL");
 req(act.controller_git_blob===S.controller.record.computed_git_blob&&act.workflow_git_blob===S.workflow.record.computed_git_blob&&act.spec_git_blob===S.spec.record.computed_git_blob,"activation selected pins");
 const oldAct=JSON.parse(B.selected.inactive.body);oldAct.controller_git_blob=act.controller_git_blob;oldAct.workflow_git_blob=act.workflow_git_blob;req(same(oldAct,act),"numeric activation delta pins only");
 req(S.workflow.body===B.selected.workflow.body.replace(B.selected.controller.record.computed_git_blob,S.controller.record.computed_git_blob),"numeric workflow pin only");
 req(S.workflow.body.includes("fetch-depth: 2")&&S.workflow.body.includes("persist-credentials: false"),"source checkout unchanged");
 req(same(approval.selected,{controller:S.controller.record,spec:S.spec.record,workflow:S.workflow.record})&&same(approval.target,spec.target)&&approval.native_processes===0,"approval binds corrected source and exact DATA scope");
 const oldApproval=JSON.parse(B.selected.approval_template.body);oldApproval.selected=approval.selected;req(same(oldApproval,approval),"approval only dependent records");
 req(S.approval_template.record.bytes<=16384&&S.clearance_template.record.bytes<=16384,"unfilled document templates within bound");
 const pf=block(after,"source_preflight");
 for(const t of ['read_json(workspace/safe_relative(w["activation_path"]),65536)','set(delivery) == {"root_host_review","fresh_carrier_clearance"}','{w["active_path"]:"A",w["activation_path"]:"M"}','fresh_carrier_clearance=None,root_document_bodies=None','[source["source_commit"],activation["base_commit"]]','review["selected"] == {"controller":own,"spec":identity(raw),"workflow":wr}','clearance["base_commit"] == activation["base_commit"]','clearance["data_intake_requests"] == 0','clearance["archive_body_held"] is False','clearance["no_closed_log_or_native_replay"] is True'])req(pf.includes(t),"preflight predicate "+t);
 req(pf.includes('delivery["root_host_review"]')&&pf.includes('delivery["fresh_carrier_clearance"]'),"two correctly joined inline roles");
 req(act.workflow_path===spec.workflow.active_path&&spec.workflow.activation_path.endsWith("/run-activation.json"),"same two activation paths");
 const contract=JSON.parse(S.contract.body),midContract=JSON.parse(B.selected.contract.body),delivery=contract.activation.root_document_delivery;
 req(same(contract.selected,{controller:S.controller.record,spec:S.spec.record,workflow:S.workflow.record,inactive:S.inactive.record}),"contract selected records");
 req(same(delivery.exact_roles,["root_host_review","fresh_carrier_clearance"])&&delivery.inactive_value===null&&delivery.maximum_decoded_bytes_per_document===16384&&delivery.maximum_base64_characters_per_document===21848&&delivery.unchanged_activation_maximum_bytes===65536,"contract exact delivery bounds");
 req(delivery.metadata_http_requests===0&&delivery.local_git_object_database_required===false,"no metadata availability assumption");
 req(same(delivery.numeric_contract,{integer_only:true,safe_integer_maximum_absolute_value:9007199254740991,negative_zero:false,fractional_forms:false,exponent_forms:false,non_finite_constants:false,duplicate_object_keys:false,historical_original_json_unchanged:true}),"numeric contract literal");
 const ec=clone(midContract);ec.selected=contract.selected;ec.activation.root_document_delivery.numeric_contract=delivery.numeric_contract;req(same(ec,contract),"contract only pins plus numeric requirement");
 req(contract.activation.original_approval_and_clearance_bodies_must_be_published_in_clean_base===false,"immediate-parent cycle removed");
 req(same(contract.activation.exact_two_changes,{[spec.workflow.active_path]:"A",[spec.workflow.activation_path]:"M"}),"contract exact two changes");
 const recipe=JSON.parse(S.recipe.body),er=JSON.parse(B.selected.recipe.body);er.root_only_activation.approval_template=S.approval_template.record;
 er.root_only_activation.steps[1]+=" Numeric fields must use canonical JSON integers in the exact safe range; duplicate keys, negative zero, fractions, exponents and non-finite constants are rejected only in these two inline documents.";
 req(same(er,recipe),"recipe only approval pin and precise numeric requirement");
 req(recipe.root_only_activation.source_commit===null&&recipe.root_only_activation.base_commit===null&&recipe.root_only_activation.root_approval===null&&recipe.root_only_activation.fresh_data_clearance===null,"recipe authority NULL");
 req(S.inactive.record.bytes+2*21848+1024<65536,"conservative encoded activation space without fixture");
 req(I.current_execution===null&&I.current_approval===null&&I.current_clearance===null&&I.current_activation===null,"review current fields NULL");
 req(Object.values(I.operations).every(v=>v===0),"no forbidden operation");
 return {schema:"p196-older-high-root-document-independent-source-checks-v1",status:"PASS_INDEPENDENT_SOURCE_ONLY_BOUNDED_INLINE_ROOT_DOCUMENTS",selected:Object.fromEntries(Object.entries(S).map(([k,w])=>[k,w.record])),complete_inverse:I.full_inverse.record,numeric_inverse:I.numeric_inverse.record,reused_author_counts:[282,125],source_counts:{supplied:9,preflight:12,runtime:13},native_processes:0,source_findings:{numeric_objection_closed:true,whole_identity_before_parse:true,strict_duplicate_and_safe_integer_JSON:true,canonical_bounded_base64:true,exact_two_activation_paths:true,acquisition_export_collection_main_literal:true},checks,operations:I.operations,qualification:"Independent source/data/inverse review only. No actual Root documents, archive bytes, extraction success or mathematical credit are asserted.",check_count:checks.length};
}
