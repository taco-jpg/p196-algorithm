function checkHead13Templates(load,H) {
  const b=load("head13/baseline_inputs_actual"),x=load("head13/inputs_template"),v=x.value;
  const c=load("head13/restoration_contract").value,r=load("head13/restoration").value;
  const w=load("head13/workflow_template"),oldw=load("head13/baseline_workflow_actual");
  const a=load("head13/metadata_aliases").value,rows=[];
  const same=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
  const check=(name,ok,detail=null)=>rows.push({name,pass:Boolean(ok),detail});
  const pin=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256});
  for(const key of ["controller","inputs_template","workflow_template","parser","inputs_template_inverse","workflow_template_inverse","parser_inverse"])
    check("complete byte identity "+key,same(H.pin(load("head13/"+key).raw),load("head13/"+key).pin));
  check("ready false",v.ready===false);
  check("stage not assigned",v.source_stage_commit===null&&v.source_stage_tree===null);
  check("fixture not assigned",v.tests===null&&v.fixture_author===null&&v.fixture_inverse===null);
  check("independent reviews not assigned",["restoration_review","restoration_comparison","controller_review","controller_comparison"].every(k=>v[k]===null));
  for(const key of ["branch","workflow","source_checkpoint"])check("contract "+key,v[key]===c[key]);
  check("schema matches controller",load("head13/controller").raw.includes(JSON.stringify(v.schema)));
  check("scope exact",same(v.scope,r.scope));
  check("selected sources2",r.subjects.length===2);
  check("originals57",r.scope.original_dependencies===57);
  check("foundation50",r.scope.accepted191_dependencies===50);
  check("other originals7",r.scope.other_original_dependencies===7);
  check("modules59",r.scope.total_modules===59);
  check("prints6",r.subjects.reduce((n,s)=>n+s.axiom_commands.length,0)===6);
  check("first data prints0",r.subjects[0].axiom_commands.length===0);
  check("last source prints6",r.subjects[1].axiom_commands.length===6);
  check("fixed37",v.required_synthetic_tests===37&&v.import_layout_verification.synthetic_fixture_requirement===37);
  for(const key of ["toolchain","limits","actions","selected_official_modules","official_success_authentication_basis","recent_originals_api"])
    check("complete inherited "+key,same(v[key],b.value[key]));
  check("current controller",same(v.controller,load("head13/controller").pin));
  check("current RESTORATION",same(v.restoration,load("head13/restoration").pin));
  check("current history",same(v.subject_history,load("head13/subject_history").pin));
  check("official Forward API",same(v.forward_official_originals_api,load("head13/forward_api").pin));
  check("complete prior setup failure retained",same(v.baseline_provenance.previous_setup_failure_history,b.value.setup_failure_history));
  check("no Head13 prior failure claimed",!Object.prototype.hasOwnProperty.call(v,"setup_failure_history"));
  check("complete prior provenance retained",same(v.baseline_provenance.whole_prior_provenance,b.value.baseline_provenance));
  check("complete prior source packet retained",same(v.baseline_provenance.previous_source_packet,b.value.source_packet));
  check("actual prior commit bound",v.baseline_provenance.actual_commit===b.commit);
  check("metadata20",Object.keys(v.staged_metadata_bindings).length===20);
  for(const [name,p]of Object.entries(a)){
    if(name==="RESTORATION.json")check("explicit RESTORATION alias",same(v.restoration,pin(p)));
    else if(name==="OFFICIAL_AUTHENTICATION_BASIS.json")check("explicit basis alias",same(v.official_success_authentication_basis,pin(p)));
    else check("staged alias "+name,same(v.staged_metadata_bindings[name],pin(p)));
  }
  check("Native195 not adopted",v.qualification.native195_raw_adoption===false);
  check("raw Native33 required",v.qualification.native33_raw_verification==="REQUIRED_BEFORE_INSTALL_FOR_SELECTED_TWO_ORIGINALS");
  check("raw official Forward required",v.qualification.forward_official_raw_verification==="REQUIRED_BEFORE_INSTALL_FOR_SELECTED_ONE_ORIGINAL");
  check("GuardedForward qualification",v.qualification.GuardedForward==="QUALIFIED_LOCAL_PASS");
  check("Membership qualification",v.qualification.PrefixTreeMembership==="QUALIFIED_LOCAL_FIRST_PASS_INDEPENDENT_SOURCE_REVIEW_PENDING");
  check("no canonical acceptance",v.qualification.canonical_acceptance===false);
  check("no ledger adoption",v.qualification.ledger_adoption===false);
  check("workflow frozen INPUTS digest",w.raw.includes("P196_INPUTS_SHA256: "+x.pin.sha256));
  check("workflow branch",w.raw.includes("      - "+c.branch+"\n"));
  check("workflow actual filename",w.raw.includes("/"+c.workflow+"\n"));
  check("workflow owned prefix",w.raw.includes('gate = Path("'+c.owned_prefix+'/gate")'));
  check("workflow fixed37 count",w.raw.includes('cfg["required_synthetic_tests"] != 37'));
  check("workflow AST before fixture",w.raw.indexOf("ast.parse(")<w.raw.indexOf("timeout --signal=TERM --kill-after=5s 120s"));
  check("fixture before native",w.raw.indexOf('exit "$fixture_rc"')<w.raw.indexOf("Restore57"));
  for(const literal of ["timeout-minutes: 200","--kill-after=5s 120s","2147483648","--kill-after=15s 185m","cancel-in-progress: false","fetch-depth: 3","persist-credentials: false","contents: read","retention-days: 90","compression-level: 0","overwrite: false","if: always()"])
    check("workflow unchanged limit or retention "+literal,w.raw.includes(literal)&&oldw.raw.includes(literal));
  for(const value of Object.values(v.actions))check("unchanged action "+value,w.raw.includes(value)&&oldw.raw.includes(value));
  check("attempt1 only",w.raw.includes('os.environ["GITHUB_RUN_ATTEMPT"] != "1"'));
  check("native rc preserved",w.raw.includes('controller_rc="${controller_pipeline[0]}"'));
  check("tee rc preserved",w.raw.includes('stdout_tee_rc="${controller_pipeline[1]}"'));
  const pi=load("head13/parser_inverse").value,p=load("head13/parser").raw;
  check("136-byte parser insertion",pi.operations[0].inserted_bytes===136);
  check("parser exact whole inverse",p.replace(pi.operations[0].after,"")===load("native11/parser").raw);
  check("parser emitter prefix",pi.prefix===c.protocol_prefix&&load("head13/controller").raw.includes(pi.prefix));
  check("parser emitter schema",pi.schema_value===c.retention_schema&&load("head13/controller").raw.includes(pi.schema_value));
  check("no parser invocation claimed",pi.parser_factory_invocations===0&&pi.parser_function_invocations===0);
  const wi=load("head13/workflow_template_inverse").value;
  let back=w.raw;for(const op of [...wi.operations].reverse())back=back.split(op.after).join(op.before);
  check("workflow eight-operation whole inverse",wi.operations.length===8&&back===oldw.raw);
  const ii=load("head13/inputs_template_inverse").value,cb=JSON.parse(x.raw);
  for(const op of [...ii.operations].reverse()){if(op.had_before)cb[op.key]=op.before;else delete cb[op.key];}
  check("INPUTS 33-field whole inverse",ii.operations.length===33&&JSON.stringify(Object.fromEntries(ii.baseline_key_order.map(k=>[k,cb[k]])),null,2)+"\n"===b.raw);
  return {schema:"p196-head25-thirteen-cover-two-template-static-comparison-v1",
    status:rows.every(x=>x.pass)?"PASS_SOURCE_ONLY":"FAILED_SOURCE_ONLY",
    bindings:{controller:load("head13/controller").pin,restoration:load("head13/restoration").pin,
      inputs:x.pin,workflow:w.pin,parser:load("head13/parser").pin},
    checks:rows,counts:{total:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length},
    source_invocations:0,fixture_invocations:0,controller_invocations:0,parser_invocations:0,
    original_evidence_access:0,raw_object_decodes:0,ready:false,
    pending:["current_fixed37_source_and_peer","independent_control_metadata_template_peer","exact_source_stage_candidate_release","hosted_AST_and37","original_raw_identity_gates"]};
}
