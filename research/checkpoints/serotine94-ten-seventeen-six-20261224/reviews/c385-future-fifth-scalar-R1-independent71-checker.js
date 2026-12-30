function review(I,U){
 const checks=[];function ck(id,pass,detail=null){checks.push({id,pass:!!pass,detail});if(!pass)throw Error(id);}
 for(const[k,b]of Object.entries(I)){ck(k+":blob",U.git(b.raw)===b.pin.blob);ck(k+":bytes",U.bytes(b.raw)===b.pin.bytes);ck(k+":sha256",U.sha256(b.raw)===b.pin.sha256);}
 const inv=JSON.parse(I.inverse.raw),old=I.old.raw,now=I.source.raw,rec=JSON.parse(I.original_recovery.raw),N=rec.mathematical_result;
 ck("exact-R0",U.git(old)===inv.original.blob&&U.bytes(old)===inv.original.bytes&&U.sha256(old)===inv.original.sha256);
 ck("exact-R1",U.git(now)===inv.selected.blob&&U.bytes(now)===inv.selected.bytes&&U.sha256(now)===inv.selected.sha256);
 ck("six-declared-edits",inv.edits.length===6);
 let made=old;const editRows=[];for(let i=0;i<inv.edits.length;i++){const e=inv.edits[i],n=made.split(e.old).length-1;ck("edit"+i+":unique-before",n===1);editRows.push({index:i,old_offset:made.indexOf(e.old),old:e.old,new:e.new});made=made.replace(e.old,e.new);}
 ck("whole-forward",made===now);let restored=now;for(let i=inv.edits.length-1;i>=0;i--){const e=inv.edits[i];ck("edit"+i+":unique-after",restored.split(e.new).length-1===1);restored=restored.replace(e.new,e.old);}ck("whole-inverse",restored===old);
 function header(raw,name){const re=new RegExp("^(?:private )?(?:theorem|def) "+name+"\\b","m"),m=raw.match(re);if(!m)throw Error(name);const start=m.index,end=raw.indexOf(":=",start);return raw.slice(start,end).trimEnd();}
 function block(raw,name){const re=new RegExp("^(?:private )?(?:theorem|def) "+name+"\\b","m"),m=raw.match(re),start=m.index;const tail=raw.slice(start),next=tail.slice(1).search(/\n(?:private theorem|theorem|def|end) /);const end=next<0?raw.length:start+next+1;return raw.slice(start,end).replace(/^#check [^\n]+\n?/gm,"").trimEnd();}
 const publicName="c_one_future_fifth_scalar",predicate="COneFutureFifthEquations";
 ck("literal-public-full19",header(old,publicName)===header(now,publicName));
 ck("literal-predicate18-definition",block(old,predicate)===block(now,predicate));
 for(const name of ["terminal_scalar","growing_nine_scalar","middle_scalar","first_scalar"])ck("literal-private-header:"+name,header(old,name)===header(now,name));
 for(const name of ["growing_nine_scalar","first_scalar"])ck("literal-unchanged-proof:"+name,block(old,name)===block(now,name));
 ck("main-only-isolated-upper",block(old,publicName).replace(inv.edits[4].old,inv.edits[4].new)===block(now,publicName));
 const names=header(now,publicName).match(/\(([A-Za-z0-9_ ]+) : Nat\)/)[1].trim().split(/\s+/);
 ck("18-values-plus-data",names.length===18&&header(now,publicName).includes("(data : COneFutureFifthEquations"));
 ck("predicate-18-values",header(now,predicate).match(/\(([A-Za-z0-9_ ]+) : Nat\)/)[1].trim().split(/\s+/).length===18);
 ck("audit-literal-pin",U.git(I.audit.raw)===inv.unchanged_audit.blob&&U.bytes(I.audit.raw)===inv.unchanged_audit.bytes&&U.sha256(I.audit.raw)===inv.unchanged_audit.sha256);
 ck("audit-import",I.audit.raw.startsWith("import "+inv.unchanged_public_module+"\n"));
 ck("audit-namespace",I.audit.raw.includes("open "+inv.unchanged_public_module.slice(5)));
 ck("audit-binder-order",I.audit.raw.includes("("+names.join(" ")+" : Nat)"));
 ck("audit-full-type-and-predicate",I.audit.raw.includes("#check (COneFutureFifthEquations :")&&I.audit.raw.includes("#check (c_one_future_fifth_scalar :"));
 const conclusion=header(now,publicName).slice(header(now,publicName).lastIndexOf(") :")+3).trim().replace(/\s+/g," ");
 ck("audit-complete-conclusion",I.audit.raw.replace(/\s+/g," ").includes(conclusion));
 ck("one-exact-axiom-query",U.eq([...I.audit.raw.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[publicName]));
 const landmarks=[...now.matchAll(/^#check ([A-Za-z0-9_]+)$/gm)].map(x=>({name:x[1],offset:x.index}));
 ck("five-private-landmarks",U.eq(landmarks.map(x=>x.name),["terminal_scalar","growing_nine_scalar","middle_scalar","first_scalar","growing_upper_scalar"]));
 for(const l of landmarks)ck("landmark-after-private:"+l.name,now.indexOf("private theorem "+l.name)<l.offset);
 ck("same-imports",U.eq([...old.matchAll(/^import .+$/gm)].map(x=>x[0]),[...now.matchAll(/^import .+$/gm)].map(x=>x[0])));
 ck("same-options",U.eq([...old.matchAll(/^set_option .+$/gm)].map(x=>x[0]),[...now.matchAll(/^set_option .+$/gm)].map(x=>x[0])));
 ck("same-namespace",U.eq([...old.matchAll(/^(?:namespace|end) .+$/gm)].map(x=>x[0]),[...now.matchAll(/^(?:namespace|end) .+$/gm)].map(x=>x[0])));
 const clean=now.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 ck("no-shortcut-or-cap-change",!/(?:^|\n)\s*(?:axiom|sorry|admit|unsafe)\b|native_decide|#eval|set_option\s+(?:maxHeartbeats|maxRecDepth)/.test(clean));
 ck("original-exact-run",rec.original_run.id===52695205632&&rec.original_run.attempt===1&&rec.original_run.job_id===163081233094);
 ck("original-zero-acceptance",N.accepted_endpoints===0&&N.accepted_targets.length===0);
 ck("original-no-replay-audit",N.target_official_replay_invocations===0&&N.target_imported_audit_invocations===0);
 ck("original-timeout-source",N.target_statuses[0].source.blob===I.old.pin.blob&&N.target_statuses[0].status==="COMPILE_TIMEOUT");
 ck("original-empty-log",N.target_statuses[0].actual_compiler_log.bytes===0);
 ck("original-cap-1200",N.target_statuses[0].wall_seconds_limit===1200&&N.target_statuses[0].controller_reported_returncode===124);
 ck("two-old-consumers-skipped",N.target_statuses.slice(1).every(x=>x.status==="SKIPPED_PENDING_DEPENDENCY"&&x.proof_stage_invocations===0));
 ck("no-slow-declaration-claim",now.includes("The slow declaration was not identified")&&inv.diagnosis.includes("not an observed theorem-specific failure"));
 const mathematical_assessments=[
{id:"A01",result:"PASS",finding:"The complete equations predicate and full19 public theorem header are byte-conserved. All18 scalar values/carries remain independent Nat inputs."},
{id:"A02",result:"PASS",finding:"terminal_scalar: highM with m5<=1 gives M>=9. For10<=M<=12, both residues unwrap and K=2M+m5-20<=5, contradicting highK and k5<=1. Therefore M9."},
{id:"A03",result:"PASS",finding:"After M9, the first quotient forces m5=1, the emitted K is9, the next quotient forces k5=1, and the final two residues are zero."},
{id:"A04",result:"PASS",finding:"growing_nine_scalar is unchanged. Splitting D0/1 under the retained N bound and reflected quotient gives precisely N7 or16; no carry identification is introduced."},
{id:"A05",result:"PASS",finding:"middle_scalar first derives R,Q<=9 from the exact zero quotients and Q=2R+r5. If P9, the next emission is9 or0, contradicting N7/16."},
{id:"A06",result:"PASS",finding:"If Q9, highQ forces q5=0 and outP gives P9, already impossible. Hence Q<=8 and P=2Q+1+q5."},
{id:"A07",result:"PASS",finding:"D0 gives P<=8 and N=2P+1+p5. N7 gives P3,Q1,R0; N16 gives P7,Q3,R1. Thus the declared R0/1 implication follows."},
{id:"A08",result:"PASS",finding:"D1 and P!=9 give10<=P<=18. Both next residues unwrap, giving N+19=2P+p5. N7 yields P13,Q6,R3; N16 yields P17,Q8,R4."},
{id:"A09",result:"PASS",finding:"first_scalar is unchanged. The exact S bound and its own reflected quotient convert the retained R alternatives to D0/S0,1,10 and D1/S2,3,11,12."},
{id:"A10",result:"PASS",finding:"The new growing_upper_scalar is valid without any bound on N: the first residue is<=9. D0 gives delayed residue2+n4<=3; D1 gives1+n4<=2. Thus M<=12."},
{id:"A11",result:"PASS",finding:"The main theorem destructures all32 conjunction fields in the original order. The isolated upper bound receives exactly D,N,M,n4 and bitD,bitN4,outM; every later helper call remains literal."},
{id:"A12",result:"PASS",finding:"The terminal conclusion projections remain M=terminal.1, K=terminal.2.2.1, H=terminal.2.2.2.2, m5=terminal.2.1 and k5=terminal.2.2.2.1. The public result is unchanged."},
{id:"A13",result:"PASS",finding:"Five private #check commands occur after their owning declarations. They only display types; no #eval, native_decide, resource option, imported module, public premise or conclusion is changed."},
{id:"A14",result:"PASS",finding:"All six literal edit spans reconstruct every R1 byte and reverse every R0 byte. The unchanged full19/predicate18 imported audit has the original ordered binders, full conclusion and one exact axiom query."},
{id:"A15",result:"PASS_WITH_NATIVE_PENDING",finding:"The recovered original is a single1200-second compile timeout with an empty log and zero replay/audit/acceptance. No slow declaration or mathematical error was identified. Static proof decomposition does not establish native elaboration time or acceptance."}
];
 return {schema:"P196_C385_FUTURE_FIFTH_SCALAR_R1_GENUINE_WHOLE_SOURCE_API_REVIEW_V1",reviewer:"proof_inventory",genuine_independent:true,status:"WHOLE_SOURCE_API_REVIEW_PASS_NATIVE_NOT_RUN",reviewed_source:I.source.pin,reviewed_audit:I.audit.pin,reviewed_inverse:I.inverse.pin,prior_source:I.old.pin,reused_prior_peer:I.prior_peer.pin,reused_original_recovery:I.original_recovery.pin,check_count:checks.length,all_checks_pass:checks.every(x=>x.pass),checks,mathematical_assessment_count:mathematical_assessments.length,mathematical_assessments,complete_selected_source:now,complete_imported_audit:I.audit.raw,complete_public_type:header(now,publicName),complete_predicate_definition:block(now,predicate),complete_edit_spans:editRows,private_type_landmarks:landmarks,scope:{module:inv.unchanged_public_module,full_public_inputs:19,predicate_inputs:18,new_private_helper_inputs:7,whole_selected_source:true,whole_current_API:true,whole_transitive_context:false},blocking_findings:[],subject_corrections:[],source_edits:0,disclosure:"Root authored R0 and R1. PI previously independently reviewed R0 in PI396; that prior receipt is reused, not executed. This is the distinct current whole-R1 source/proof/API review. Prior bounded terminal arithmetic support is not counted as an independent whole review. No selected source is authored by this reviewer.",native_status:"R1_NOT_RUN; R0_COMPILE_TIMEOUT",native_executed:false,accepted_proofs_rebuilt:0,accepted_objects_replayed:0,old_author_or_review_programs_replayed:0,finite_diagnostics_reexecuted:0,original_endpoint_calls:0,opaque_reads:0,ref_actions:0};
}