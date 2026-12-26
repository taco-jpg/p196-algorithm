function reviewTwoElevenNine(i,U,G){
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass});
 const pin=t=>{const b=U.utf8encode(t);return{bytes:b.length,sha256:U.sha256(b),git_blob:G(b,U)}};
 const cp=(name,t,p)=>{const a=pin(t);for(const k of["bytes","sha256","git_blob"])ck(name+" "+k,a[k]===p[k]);return a};
 const f=i.files,s=f.source.content,a=f.audit.content,api=JSON.parse(f["API_BINDINGS.json"].content),reuse=JSON.parse(f["REUSE_AND_DEPENDENCY_BINDINGS.json"].content),assembly=JSON.parse(f["SOURCE_ASSEMBLY.json"].content),adapt=JSON.parse(f["SCALAR_ADAPTATION_FRAMES.json"].content),scalar=JSON.parse(f["NEW_SCALAR_RESULT.json"].content);
 const sp=cp("current source",s,api.source),ap=cp("current audit",a,api.audit);
 ck("paired source origin",api.source.commit===i.source_pair&&api.audit.commit===i.source_pair);
 ck("actual source blob",sp.git_blob===f.source.sha);ck("actual audit blob",ap.git_blob===f.audit.sha);
 ck("exact two imports",JSON.stringify([...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]))===JSON.stringify(["P196.Foundations.LychrelDigitSums","P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock"]));
 ck("audit import exact",a.startsWith("import "+api.module+"\n"));
 ck("namespace exact",s.includes("namespace "+api.module+"\n")&&s.endsWith("end "+api.module+"\n"));
 ck("no unfinished or nonkernel proof declarations",!/\b(sorry|admit|sorryAx|axiom|native_decide|unsafe)\b/.test(s)&&!/\b(sorry|admit|sorryAx|axiom|native_decide|unsafe)\b/.test(a));
 for(const x of["set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 4000000"])ck("strict option "+x,s.includes(x)&&a.includes(x));
 const receiptRows=[];
 for(let n=0;n<reuse.accepted_donor_receipts.length;n++){const d=reuse.accepted_donor_receipts[n],actual=i.receipts[n];cp("accepted receipt "+n,actual.content,d.pin);ck("receipt blob "+n,actual.sha===d.pin.git_blob);const r=JSON.parse(actual.content);ck("established accepted receipt "+n,r.transcript_valid===true&&r.checks_failed===0&&r.full_cohort_native_acceptance===true);receiptRows.push(...r.accepted)}
 ck("six accepted private donors",reuse.private_declarations.length===6&&reuse.donor_files.length===3);
 for(const d of reuse.donor_files){const actual=i.donors[d.key];cp("donor file "+d.key,actual.content,d.pin);ck("donor actual blob "+d.key,actual.sha===d.pin.git_blob);ck("donor native source identity "+d.key,receiptRows.some(r=>r.source_sha256===d.pin.sha256&&r.source_bytes===d.pin.bytes&&r.status==="STANDALONE_ACCEPTED_MODULE"))}
 for(const d of reuse.private_declarations){const donor=reuse.donor_files.find(x=>x.commit===d.origin.commit&&x.path===d.origin.path);cp("private block "+d.name,d.whole,d.pin);ck("current literal private "+d.name,s.split(d.whole).length===2);ck("accepted literal private "+d.name,!!donor&&i.donors[donor.key].content.split(d.whole).length===2);ck("private visibility "+d.name,/^private (def|theorem) /.test(d.whole))}
 cp("accepted public clock source",i.clock.content,reuse.public_clock.pin);ck("actual clock blob",i.clock.sha===reuse.public_clock.pin.git_blob);
 const clockType=i.clock.content.match(/^theorem two_incoming_two_eleven_clock([\s\S]*?):= by\n/m);
 ck("exact original eleven-parameter clock API",!!clockType&&clockType[1]===reuse.public_clock.raw_type);
 ck("complete clock profile definition",i.clock.content.includes(reuse.public_clock.profile_definition));
 ck("public clock called with original eleven arguments",s.includes(reuse.public_clock.full_name+"\n      v q V Q hv hq hVQ hvq hW h0 h1")&&(s.split(reuse.public_clock.full_name).length===2));
 ck("accepted public clock proof not copied",!s.includes("private theorem two_incoming_two_eleven_clock")&&!s.includes("theorem all_clock_eleven_eighteen_impossible"));
 ck("complete source assembly",assembly.header+assembly.segments.map(x=>x.content).join("")+assembly.footer===s);
 ck("six reused and two new source segments",assembly.segments.length===8&&assembly.segments.filter(x=>x.kind==="exact_private_donor").length===6);
 for(let j=0;j<assembly.segments.length;j++)cp("assembly segment "+j,assembly.segments[j].content,assembly.segments[j].pin);
 let forward=adapt.before,inverse=adapt.after;
 ck("five scalar edit frames",adapt.patches.length===5);
 for(const x of adapt.patches){ck("unique scalar forward "+x.before,forward.split(x.before).length===2);forward=forward.replace(x.before,x.after)}
 for(const x of [...adapt.patches].reverse()){ck("unique scalar inverse "+x.after,inverse.split(x.after).length===2);inverse=inverse.replace(x.after,x.before)}
 cp("scalar before",adapt.before,adapt.before_pin);cp("scalar after",adapt.after,adapt.after_pin);
 ck("complete scalar inverse",forward===adapt.after&&inverse===adapt.before);
 ck("scalar donor and candidate exact",i.donors.five_nine_accepted.content.includes(adapt.before)&&s.includes(adapt.after));
 ck("single new scalar diagnostic preserved",scalar.executions===1&&scalar.assignments===304&&scalar.antecedents===1&&scalar.failures===0&&scalar.old_scalar_diagnostics_reexecuted===false&&scalar.native_execution===false);
 ck("new scalar exact retained wrap witness",JSON.stringify(scalar.witnesses)===JSON.stringify([{x:9,l:0,a:0,h:1,j:1,pass:true}]));
 const ps=[...s.matchAll(/^theorem ([A-Za-z0-9_]+)([\s\S]*?):= by\n/gm)],qs=[...a.matchAll(/^example([\s\S]*?):= by\n  exact ([A-Za-z0-9_.]+) ([^\n]+)/gm)];
 const short="two_incoming_two_eleven_nine_third_profile",name=api.module+"."+short,t=ps[0]?.[2]||"";
 ck("sole full endpoint",ps.length===1&&qs.length===1&&api.endpoints.length===1&&ps[0]?.[1]===short&&api.endpoints[0]===name&&qs[0]?.[2]===name);
 ck("byte-identical raw source and audit type",t===qs[0]?.[1]);
 ck("twelve explicit callers in original order",qs[0]?.[3]==="v q V Q hv hq hVQ hvq hW h0 h1 h2"&&api.explicit_argument_counts[name]===12);
 ck("saved raw type maps",api.raw_public_types[name]===t&&api.raw_expanded_types[name]===t);
 ck("saved complete type maps",api.full_public_types[name]===t.trim()&&api.full_expanded_types[name]===t.trim());
 cp("raw public type",t,api.type_pin[name]);cp("trimmed public type",t.trim(),api.trimmed_type_pin[name]);
 ck("only new caller is emitted column2",t.startsWith(reuse.public_clock.raw_type.slice(0,reuse.public_clock.raw_type.indexOf("\n    (h1 :")))&&t.includes("(h2 : nextColumns q Q 2 = 9)"));
 for(const [n,v]of Object.entries({same_v:"Admissible V v",same_q:"Admissible Q q",widths:"6 ≤ V ∧ 7 ≤ Q ∧ V+1 = Q",same_next_width:"nextWidth v V = Q",same_full_join:"∀ i, i < Q → nextColumns v V i = q i",nongrowing_q:"nextWidth q Q = Q",actual_q_bit:"∃ b : Nat, b ≤ 1",q_prefix:"[q 0,q 1,q 2] = [1,5,9+5*b]",q_low:"[carry q 0,carry q 1,carry q 2,carry q 3] = [0,0,0,b]",q_high:"[carry q Q,carry q (Q-1),carry q (Q-2),carry q (Q-3)] = [0,0,1,1]",zero_arm:"b = 0 ∧ ∃ a c h : Nat",zero_prefix:"[v 0,v 1,v 2] = [10,4+9*a,5+9*c]",zero_low:"[0,1,a,c]",zero_high:"[1,a,c,h]",zero_boundary:"V = 6 → h = c",one_arm:"b = 1 ∧ 7 ≤ V ∧ 8 ≤ Q",one_prefix:"[v 0,v 1,v 2] = [10,4,9]",one_low:"[0,1,0,0]",one_high:"[1,0,1,1]"}))ck("retained full conclusion "+n,t.includes(v));
 ck("source/audit axiom print",s.includes("#print axioms "+short+"\n")&&a.includes("#print axioms "+name+"\n"));
 ck("all four typed width contradictions",(s.match(/have hfalse : \(0 : Nat\) = 1 :=/g)||[]).length===4&&(s.match(/cases hfalse/g)||[]).length===4);
 ck("same reflected indices normalized",["Q-3 = 2","Q-3 = 3","V-3 = 2","V-3 = 3"].every(x=>s.includes(x)));
 ck("all q low/high fields use actual bit",s.includes("hqWidth,carry q 3,hbb")&&s.includes("have hbone : carry q 3 = 1 := by omega"));
 ck("native and custody remain pending",api.native_acceptance===false&&reuse.native_acceptance===false&&reuse.imported_provider_custody.status==="UNRESOLVED_CURRENT_PORTABLE_LOCATOR");
 const failures=checks.filter(x=>!x.pass);
 return{schema:"p196-independent-source-api-review-v1",status:failures.length?"BLOCKED":"SOURCE_API_PASS_NATIVE_PENDING",reviewer:"Root95",reviewer_agent:"/root",author:"R134 / verification_access",authorship_disclosure:i.reviewer_disclosure,reviewed_commit:i.source_pair,source_pair:i.source_pair,source_snapshot:i.source_pair,source_docs:i.source_docs,source_final:i.source_final,module:api.module,source:{commit:i.source_pair,path:api.source.path,...sp,git_blob_sha1:sp.git_blob},audit:{commit:i.source_pair,path:api.audit.path,...ap,git_blob_sha1:ap.git_blob},endpoints:[name],full_public_types:{[name]:t.trim()},full_expanded_types:{[name]:t.trim()},raw_public_types:{[name]:t},raw_expanded_types:{[name]:t},explicit_argument_counts:{[name]:12},trimmed_type_pins:{[name]:pin(t.trim())},checks_passed:checks.length-failures.length,checks_failed:failures.length,check_details:checks,blockers:failures,mathematical_findings:i.mathematical_findings,private_literal_donors:6,new_scalar_diagnostics_reexecuted:0,accepted_public_proofs_reproved:false,old_native_replays:0,native_commands:0,original_endpoint_requests:0,binary_acquisitions:0,ref_mutations:0,native_acceptance:false,P196_status:"UNDECIDED",qualification:"Complete-source/API/reuse review of a new generic necessary third-column profile. Native acceptance and portable clock-object custody remain separate pending obligations. No occurrence, Entry, First228, physical realization or final P196 proof is inferred."};
}
