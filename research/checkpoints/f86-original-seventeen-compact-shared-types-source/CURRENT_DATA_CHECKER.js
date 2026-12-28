
function verifyOriginal17SharedTypes(files,H){
 const R=new Function(files["BUILD_SHARED_TYPES.js"]+"\nreturn buildCurrentSharedPacket;")()(files,H);
 const records=[...R.core.records,...R.audits.checks],check=(name,passed,detail)=>records.push({name,passed,detail});
 const fp=H.fingerprint,canon=H.canon,cp=Object.keys(R.generated).find(p=>p.startsWith("draft/Outer"));
 for(const [path,text]of Object.entries(R.generated))check("exact_generated_file:"+path,files[path]===text,fp(files[path]||""));
 const groups=[
  {file:"draft/Original17CheckedExitWitnessPorts.lean",chunks:R.core.groups.flatMap(g=>g.chunks),trim:true},
  {file:cp,chunks:R.audits.consumerDag.chunks},
  {file:"audit_proposal/Original17CheckedExitWitnessPortsLiteralBridge.lean",chunks:R.audits.witnessDag.chunks},
  {file:"audit_proposal/FullTypeAudit.lean.txt",chunks:R.audits.fullDag.chunks}
 ];
 for(const g of groups){
  const text=files[g.file],seen=new Set();
  for(const c of g.chunks){
   const actual=text.includes(c.declaration),deps=[...new Set(c.body.match(/\b(?:SharedType|LiteralShare)_[A-Za-z0-9_]+\b/g)||[])];
   const earlier=deps.every(n=>seen.has(n));
   check("transparent_decl:"+c.name,actual&&text.split(c.declaration).length===2&&c.declaration.startsWith("private abbrev ")&&earlier,{file:g.file,identity:fp(c.declaration),parameters:c.parameters,earlier_dependencies:deps,body_bytes:fp(c.body).bytes});
   seen.add(c.name);
  }
  const queries=text.split("\n").filter(l=>l.startsWith("#print axioms "));
  check("no_new_axiom_or_opaque:"+g.file,!/^(?:axiom|opaque|unsafe|sorry)\b/m.test(text),queries);
 }
 const coreOld=files["reference/e252/draft/Original17CheckedExitWitnessPorts.lean"];
 const decl=new Function(files["BUILD_SHARED_TYPES.js"]+"\nreturn declarations;")()(coreOld);
 const rhs=name=>{const d=decl.find(d=>d.name===name).text;return d.slice(d.indexOf(": Prop :=")+9).trim();};
 const strip=s=>{s=s.trim();while(s[0]==="("&&s.at(-1)===")"){let d=0,all=true;for(let i=0;i<s.length;i++){d+=(s[i]==="(")-(s[i]===")");if(!d&&i<s.length-1){all=false;break;}}if(!all)break;s=s.slice(1,-1).trim();}return s.replace(/\s+/g," ");};
 const selectors=JSON.parse(files["TYPE_SHARING_SELECTORS.json"]).operations;
 for(const [i,target]of [[0,"LegacyNineResult"],[1,"Forward26Witness"]]){
  const s=selectors[i],d=decl.find(d=>d.name===s.declaration).text,pre=d.slice(s.start_character,s.start_character+s.length_characters);
  check("exact_referenced_prefix:"+target,strip(pre)===strip(rhs(target)),{target,preimage:fp(pre),target_body:fp(rhs(target))});
 }
 const imports=t=>t.split("\n").filter(x=>x.startsWith("import ")),opts=t=>t.split("\n").filter(x=>/^(?:open |namespace |end |set_option )/.test(x));
 for(const [now,old]of [["draft/Original17CheckedExitWitnessPorts.lean","draft/Original17CheckedExitWitnessPorts.lean"],[cp,cp],["audit_proposal/Original17CheckedExitWitnessPortsLiteralBridge.lean","draft/Original17CheckedExitWitnessPortsLiteralBridge.lean"],["audit_proposal/FullTypeAudit.lean.txt","draft/FullTypeAudit.lean.txt"]]){
  check("imports_scopes_options_exact:"+now,canon(imports(files[now]))===canon(imports(files["reference/e252/"+old]))&&canon(opts(files[now]))===canon(opts(files["reference/e252/"+old])),{imports:imports(files[now]),options:opts(files[now]).filter(x=>x.startsWith("set_option"))});
 }
 const B=JSON.parse(files["CURRENT_BOUNDARY_AND_SCOPE.json"]);
 check("original17_14_five",B.original_binders===17&&B.original_premises===14&&B.conclusion_implications===5&&B.new_public_premises.length===0,{binders:B.original_binders,premises:B.original_premises,guards:B.conclusion_implications});
 check("same_witnesses_no_external_parent",canon(B.same_witnesses)===canon(["a","p","V","W"])&&B.helper_hParent_exposed_at_original_boundary===false&&B.old_specification_imported===false&&B.checked151_derived_locally===true,{same:B.same_witnesses,checked_parent:B.checked_parent});
 check("full_original_header_proof_present",files[cp].includes(B.original_source_header)&&files[cp].includes(B.source_proof)&&files[cp].includes(B.original_telescope),{header:fp(B.original_source_header),proof:fp(B.source_proof),telescope:fp(B.original_telescope)});
 const P=JSON.parse(files["DISABLED_SEQUENTIAL_NATIVE_PROPOSAL.json"]),A=JSON.parse(files["DISABLED_AUTHORITY.json"]),C=JSON.parse(files["CUMULATIVE_ATTEMPT_COST.json"]),D=JSON.parse(files["history/DIAGNOSTIC_RESULT.json"]),I=JSON.parse(files["reference/INPUT_BINDINGS.json"]);
 check("disabled_root_only",P.native_enabled===false&&A.native_enabled===false&&A.current_authorization===null&&P.root_only_activation===true&&P.current_genuine_source_and_control_review===null,{current_genuine_review:null,new_native:0});
 check("six_stages_first_failure_stop",P.sequence.length===6&&P.shared_cost.stop_on_first_failed_stage===true&&P.shared_cost.reset===false,P.sequence.map(x=>x.stage));
 for(const s of P.sequence.filter(s=>s.source))check("plan_current_source:"+s.order,canon(s.source)===canon({file:s.source.file,...fp(files[s.source.file])}),s.source);
 check("unchanged_native_limits",P.limits.memory_bytes===8589934592&&P.limits.stack_bytes===67108864&&P.limits.log_bytes===67108864&&P.limits.per_stage_wall_seconds===60&&P.limits.per_stage_cpu_seconds===60&&P.limits.one_cpu===true,P.limits);
 check("exact228_1471plus5_reference",I.objects.length===228&&I.runtime_and_standard.length===1476&&I.whole5145_runtime_equivalence_claimed===false,fp(files["reference/INPUT_BINDINGS.json"]));
 check("latest_cost_no_reset",C.consumed_seconds==="792.242640543997596"&&C.remaining_seconds==="407.757359456002404"&&P.shared_cost.already_consumed_seconds===C.consumed_seconds&&P.shared_cost.remaining_before_any_launch_seconds===C.remaining_seconds&&C.reset===false,{consumed:C.consumed_seconds,remaining:C.remaining_seconds});
 const fixed=s=>{const[a,b=""]=s.split(".");return BigInt(a)*10n**18n+BigInt((b+"0".repeat(18)).slice(0,18));};
 check("exact1200_cost_sum",fixed(C.consumed_seconds)+fixed(C.remaining_seconds)===fixed("1200"),C.ceiling_seconds);
 check("diagnostic_interval_only",D.returncode===-9&&D.timed_out===true&&D.last_marker.id==="011_before_FullFourteenResult"&&D.next_marker==="012_after_FullFourteenResult"&&D.diagnostic_object===null&&D.cause==="UNESTABLISHED",{last:D.last_marker.id,next:D.next_marker,total:D.all_attempts_seconds});
 check("old_audit_cost_and_unmeasured",P.old_full151_literal_audit_seconds==="358.672902483"&&P.shared_cost.canonical_overhead_not_bounded_by_nominal_caps===true&&P.qualification.includes("unmeasured"),{old_audit:P.old_full151_literal_audit_seconds,current_feasibility:"UNMEASURED"});
 check("no_native_or_admission_claim",B.proofs_compiled===false&&B.new_object===null&&B.global_pool_admission===false&&B.P196==="UNDECIDED",{compiled:false,object:null,P196:B.P196});
 const failed=records.filter(r=>!r.passed);
 return {schema:1,status:failed.length?"FAIL":"PASS_SOURCE_ONLY_EXACT_REPRESENTATION",checks:records.length,passed:records.length-failed.length,failed:failed.length,records,native_executions:0,old_suites_rerun:0,complete_literal_audits_compiled:false,performance:"UNMEASURED"};
}
