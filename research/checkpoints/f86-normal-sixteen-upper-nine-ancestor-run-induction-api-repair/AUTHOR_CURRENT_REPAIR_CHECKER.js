function verifyUpperNineInductionRepair(files,H) {
 const records=[];const need=(label,ok)=>{records.push({label,passed:!!ok});if(!ok)throw Error(label);};
 const j=n=>JSON.parse(files[n]);const mod="NormalSixteenUpperNineAncestorRun";
 const source=files[mod+".lean"],old=files["reference/FAILED_SOURCE.lean.txt"],audit=files[mod+"Audit.lean"];
 const delta=j("EXACT_SOURCE_DELTA.json"),scope=j("REPAIR_SCOPE.json"),api=j("PUBLIC_INTERFACES.json");
 const native=j("reference/FIRST_NATIVE_REPORT.json"),rb=j("reference/FIRST_FAILURE_PUBLICATION_READBACK.json");
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);const op=delta.operation;
 need("one exact old induction block",old.split(op.before).length-1===1);
 need("one exact corrected induction block",source.split(op.after).length-1===1);
 need("whole forward source",old.replace(op.before,op.after)===source);
 need("whole inverse source",source.replace(op.after,op.before)===old);
 need("only core API and case identifiers",op.before==="    induction n using Nat.strong_induction_on with\n    | h n ih =>"&&op.after==="    induction n using Nat.strongRecOn with\n    | ind n ih =>");
 need("old source full pin",eq(H.fingerprint(old),delta.before_source));
 need("new source full pin",eq(H.fingerprint(source),delta.after_source)&&eq(H.fingerprint(source),scope.source)&&eq(H.fingerprint(source),api.source));
 need("literal audit complete equality",audit===files["reference/UNCHANGED_LITERAL_AUDIT.lean.txt"]);
 need("literal audit exact pin",eq(H.fingerprint(audit),delta.audit_unchanged)&&eq(H.fingerprint(audit),scope.audit)&&eq(H.fingerprint(audit),api.audit));
 function blocks(s){const m=[...s.matchAll(/^(?:private )?(?:theorem|def) ([^\s(]+)/gm)];return m.map((x,i)=>({name:x[1],text:s.slice(x.index,i+1<m.length?m[i+1].index:s.length)}));}
 const before=blocks(old),after=blocks(source);need("all declaration names and order",eq(before.map(x=>x.name),after.map(x=>x.name)));
 let changed=0;
 for(let i=0;i<before.length;i++){
  const a=before[i],b=after[i],an=a.text.indexOf(":="),bn=b.text.indexOf(":=");
  need("complete header "+a.name,an>=0&&bn>=0&&a.text.slice(0,an)===b.text.slice(0,bn));
  if(a.name==="same_upper_nine_has_finite_matched_exit"){changed++;need("only finite-exit body changes",a.text.replace(op.before,op.after)===b.text);}
  else need("complete unchanged declaration "+a.name,a.text===b.text);
 }
 need("exactly one changed public proof",changed===1);
 const actual="theorem same_u26_nine_one_nine_upper_has_finite_matched_exit";
 need("entire actual51 public suffix unchanged",old.slice(old.indexOf(actual))===source.slice(source.indexOf(actual)));
 need("all source imports unchanged",eq(old.split("\n").filter(x=>x.startsWith("import ")),source.split("\n").filter(x=>x.startsWith("import "))));
 need("generic29 30 30 and actual51 interfaces",eq(api.generic_interfaces.map(x=>x.arity).concat(api.actual51_arguments.length),[29,30,30,51]));
 for(const entry of api.generic_interfaces)need("exact public source type "+entry.name,source.includes(entry.source_header));
 need("actual51 binder exact",source.includes(api.actual51_binders));
 need("no new public premises",api.additional_actual_premises===0&&delta.new_public_premises===0);
 need("no proof placeholders",!/\b(?:sorry|admit|axiom|native_decide)\b/.test(source));
 need("unavailable API absent from corrected source",!source.includes("Nat.strong_induction_on"));
 need("installed core declaration and binder",files["reference/Init_WF.lean.txt"].includes("protected noncomputable def strongRecOn\n    {motive : Nat → Sort u}\n    (n : Nat)\n    (ind : ∀ n, (∀ m, m < n → motive m) → motive n)"));
 need("installed core exact tactic syntax",files["reference/Init_Nat_Div_Basic.lean.txt"].includes("  induction n using Nat.strongRecOn with\n  | ind n ih =>"));
 need("installed core source identity",H.fingerprint(files["reference/Init_WF.lean.txt"]).sha256==="ac00ff81d233484bc2473f3a9c639dff10a749d3cc77530c7f144e77cfe8045a");
 need("installed core usage identity",H.fingerprint(files["reference/Init_Nat_Div_Basic.lean.txt"]).sha256==="944894bc7e2f1584dee70f47eb12250623af2f1a9e315f36575e696cc8b3985f");
 need("exact observed error retained",files["reference/FIRST_COMPILE.log"].startsWith("NormalSixteenUpperNineAncestorRun.lean:338:22: error: unknown constant 'Nat.strong_induction_on'\n"));
 need("closed first compile failure",native.status==="FAILED"&&native.stages.length===1&&native.stages[0].returncode===1&&native.stages[0].timed_out===false&&native.stages[0].object===null);
 need("all input postchecks passed",eq(native.stages[0].input_postcheck,{input_objects:66,standard_objects:1471,runtime_components:5,source_files:2,exact:true}));
 need("prior actual cost retained",native.current_charge_seconds==="11.44127249"&&native.all_component_seconds==="11.44127249"&&scope.exact_failure.charge_seconds==="11.44127249");
 need("original failed axiom output remains rejected",files["reference/FIRST_COMPILE.log"].includes("sorryAx")&&rb.native_acceptance===false);
 need("failure whole14 raw publication retained",rb.whole14===true&&rb.exact14_additions===true&&rb.whole_files.length===14&&rb.raw.sha===scope.exact_failure.commit);
 need("no fresh native authorization",scope.new_native_authority===null&&scope.new_native_executions===0&&delta.native_executions===0);
 need("source only status",scope.status==="SOURCE_ONLY_UNCOMPILED_INDUCTION_API_REPAIR"&&scope.root_current_review_pending===true);
 return {schema:1,status:"PASS_BOUNDED_INDUCTION_API_SOURCE_REPAIR_DATA",records,checks:records.length,failed:0,declarations:before.length,changed_declarations:1,old_source134_checks_rerun:false,native_executions:0,Lean_execution:false,new_object:null,P196:"UNDECIDED"};
}
