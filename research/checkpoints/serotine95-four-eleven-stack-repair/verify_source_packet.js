function declarations(src){
 const marks=[...src.matchAll(/^(?:(private)\s+)?(theorem|def|lemma|abbrev)\s+([A-Za-z_][A-Za-z0-9_']*)/gm)];
 return marks.map((m,i)=>{const end=i+1<marks.length?marks[i+1].index:src.search(/^#print /m);let text=src.slice(m.index,end<0?src.length:end).trimEnd();text=text.replace(/\n\s*\/--[\s\S]*$/,"").trimEnd();const at=text.indexOf(":=");return{name:m[3],private:!!m[1],kind:m[2],raw_type:text.slice(m[0].length,at),text};});
}

function binderNames(type){
 let depth=0,start=-1,names=[];
 for(let i=0;i<type.length;i++){
  const c=type[i];
  if(depth===0&&c===":")break;
  if(c==="("||c==="{"||c==="["){if(depth===0)start=i;depth++;}
  else if(c===")"||c==="}"||c==="]"){depth--;if(depth===0&&start>=0){const body=type.slice(start+1,i);const colon=body.indexOf(":");if(colon>=0)names.push(...body.slice(0,colon).trim().split(/\s+/).filter(Boolean));start=-1;}}
 }
 return names;
}

function verifyFourElevenStackRepair(I,U,G){
 const checks=[],ck=(id,ok)=>checks.push({id,status:ok?"PASS":"FAIL"});
 const pin=t=>{const b=U.utf8encode(t),h=G.gitCreate(b.length);G.update(h,b);return{bytes:b.length,sha256:U.sha256(b),git_blob:G.finish(h)};};
 const B=I.baseline,S=I.current,old=declarations(B.source.content),now=declarations(S.source.content),names=I.delta.map(d=>d.theorem);
 for(const [id,f]of Object.entries({baseline_source:B.source,baseline_audit:B.audit,prior_peer:B.peer,current_source:S.source,current_audit:S.audit,diagnostic:I.failure.diagnostic,receipt:I.failure.receipt}))ck(id+"_exact_pin",JSON.stringify(pin(f.content))===JSON.stringify(f.pin));
 ck("audit_unchanged",S.audit.content===B.audit.content);
 ck("three_exact_private_targets",JSON.stringify(names)===JSON.stringify(["growing_four_zero_third","growing_four_zero_fourth","growing_four_one_fourth"]));
 let forward=B.source.content,inverse=S.source.content;
 for(const d of I.delta){
  ck(d.theorem+"_before_exact",old.find(x=>x.name===d.theorem)?.text===d.before);
  ck(d.theorem+"_after_exact",now.find(x=>x.name===d.theorem)?.text===d.after);
  ck(d.theorem+"_unique_forward",forward.split(d.before).length===2);
  forward=forward.replace(d.before,d.after);
 }
 for(const d of [...I.delta].reverse()){ck(d.theorem+"_unique_inverse",inverse.split(d.after).length===2);inverse=inverse.replace(d.after,d.before);}
 ck("whole_forward_exact",forward===S.source.content);ck("whole_inverse_exact",inverse===B.source.content);
 ck("all20_signatures_equal",old.length===20&&now.length===20&&old.every((d,i)=>d.name===now[i].name&&d.raw_type===now[i].raw_type&&d.private===now[i].private));
 ck("other17_full_declarations_equal",old.filter(d=>!names.includes(d.name)).length===17&&old.filter(d=>!names.includes(d.name)).every(d=>now.find(x=>x.name===d.name)?.text===d.text));
 const pub=now.filter(d=>!d.private),p=pub[0],prior=JSON.parse(B.peer.content),fqn=I.module+"."+p.name,args=binderNames(p.raw_type),examples=[...S.audit.content.matchAll(/^example([\s\S]*?):=/gm)];
 ck("same_full1_public_name",pub.length===1&&p.name==="actual196_four_eleven_thirteen_affine_incoming_profile");
 ck("all16_callers",args.length===16);ck("raw_audit_type_exact",examples.length===1&&examples[0][1]===p.raw_type);
 ck("prior_genuine_report_status",prior.schema==="p196-independent-source-api-review-v1"&&prior.status==="SOURCE_API_PASS_NATIVE_PENDING"&&prior.native_acceptance===false);
 ck("prior_public_type_exact",prior.full_public_types[fqn]===p.raw_type.trim());
 ck("prior_expanded_type_exact",prior.full_expanded_types[fqn]===p.raw_type.trim());
 ck("full_audit_application",S.audit.content.includes(fqn+" "+args.join(" ")));
 ck("print_inside_namespace",S.source.content.indexOf("#print axioms "+fqn)<S.source.content.lastIndexOf("end "+I.module));
 ck("print_tail_unchanged",B.source.content.slice(B.source.content.indexOf("#print axioms"))===S.source.content.slice(S.source.content.indexOf("#print axioms")));
 for(const tag of ["import","set_option"])ck(tag+"_unchanged",JSON.stringify(S.source.content.match(new RegExp("^"+tag+" .*$","gm")))===JSON.stringify(B.source.content.match(new RegExp("^"+tag+" .*$","gm"))));
 ck("no_placeholder_customaxiom_native",!/\b(?:sorry|admit|axiom|native_decide|implemented_by)\b/.test(S.source.content));
 ck("no_linter_suppression",!/set_option\s+linter\./.test(S.source.content));
 ck("old_three_simp_all_sites",(B.source.content.match(/\bsimp_all\b/g)||[]).length===3);ck("no_new_simp_all",!/\bsimp_all\b/.test(S.source.content));
 ck("explicit_three_conjuncts",S.source.content.includes("| exact ⟨by omega, by omega, by omega⟩"));
 ck("explicit_four_conjuncts",S.source.content.includes("| refine ⟨by omega, by omega, by omega, ?_⟩"));
 ck("implication_inputs_explicit",S.source.content.includes("intro _he0 _hg1\n      omega"));
 ck("explicit_seven_conjuncts",S.source.content.includes("| exact ⟨by omega, by omega, by omega, by omega, by omega,\n        by omega, by omega⟩"));
 for(const d of I.delta){const lines=t=>t.split("\n").filter(x=>/^\s*(?:have h[a-z]Cases|rcases h[a-z]Cases)/.test(x)).map(x=>x.replace(/\s*<;>\s*$/,"").trim());ck(d.theorem+"_same_bit_splits",JSON.stringify(lines(d.before))===JSON.stringify(lines(d.after)));}
 const stage=JSON.parse(I.failure.diagnostic.content.split("\n").find(l=>l.includes("R95_HEAD117_STAGE ")).split("R95_HEAD117_STAGE ")[1]),receipt=JSON.parse(I.failure.receipt.content);
 ck("actual_stack_abort",I.failure.diagnostic.content.includes("Stack overflow detected. Aborting.")&&stage.returncode===-6);
 ck("actual_first_failed_compile",stage.name==="01-compile"&&stage.kind==="compile"&&stage.status==="FAILED"&&stage.module===I.module);
 ck("no_timeout_warning",stage.timed_out===false&&stage.interrupted===false&&stage.warning_seen===false);
 ck("failed_source_identity",stage.source_hashes_before[I.module]===B.source.pin.sha256&&stage.source_hashes_after[I.module]===B.source.pin.sha256);
 ck("all_objects_null",Object.values(stage.object_hashes_before).every(x=>x===null)&&Object.values(stage.object_hashes_after).every(x=>x===null));
 ck("zero_acceptance_three_unattempted",receipt.status==="TRANSCRIPT_VALID_NO_ACCEPTED_MODULE"&&receipt.accepted_module_count===0&&receipt.partition.accepted.length===0&&receipt.partition.unattempted.length===3);
 ck("root_parser86_clean",receipt.checks_passed===86&&receipt.checks_failed===0);
 ck("actual_run_job",receipt.identity.run_id===51954599905&&receipt.identity.job_id===160633996337&&receipt.identity.run_attempt===1);
 ck("original_strict_resources",stage.cpu_affinity.length===1&&stage.address_space_limit_bytes===8589934592&&stage.command.includes("-DwarningAsError=true")&&stage.command.includes("-j1"));
 const api={module:I.module,endpoints:[fqn],full_public_types:{[fqn]:p.raw_type.trim()},full_expanded_types:{[fqn]:examples[0][1].trim()},raw_public_types:{[fqn]:p.raw_type},raw_expanded_types:{[fqn]:examples[0][1]},argument_names:{[fqn]:args},argument_counts:{[fqn]:args.length},raw_type_bytes:{[fqn]:U.utf8encode(p.raw_type).length},trimmed_type_bytes:{[fqn]:U.utf8encode(p.raw_type.trim()).length},full_expanded_audit_matches_public_type_byte_for_byte:true,native_acceptance:false};
 return{schema:"p196-four-eleven-stack-repair-author-checks-v1",checks_passed:checks.filter(x=>x.status==="PASS").length,checks_failed:checks.filter(x=>x.status!=="PASS").length,checks,api,native_execution:false,independent_review:false,new_scalar_census:false,original_requests:0,cause_localized:false,performance_claim:false};
}
