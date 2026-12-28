const {H}=require("./hash_runtime.js");
function stable(x){return Array.isArray(x)?x.map(stable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;}
function canonical(value){return JSON.stringify(stable(value)).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));}
function zeroBranchBlocks(source){
 const ds=[...source.matchAll(/^(?:(private) )?(?:theorem|def) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)],out={};
 for(let i=0;i<ds.length;i++)out[ds[i][2]]=source.slice(ds[i].index,i+1<ds.length?ds[i+1].index:source.lastIndexOf("\nend ")).trimEnd();
 return out;
}
function extractNative119(source,audit,namespace){
 const ds=[...source.matchAll(/^(?:(private) )?(?:theorem|def) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)];
 const pubs=ds.filter(x=>!x[1]),examples=[...audit.matchAll(/^example\b/gm)];
 const rawPublic={},rawExpanded={},fullPublic={},fullExpanded={},order={},counts={},calls={};
 function binders(type){
  let i=0,names=[];
  while(i<type.length){while(i<type.length&&/\s/.test(type[i]))i++;if(type[i]!=="(")break;const start=++i;let depth=1,colon=-1;
   while(i<type.length&&depth){if(type[i]==="(")depth++;if(type[i]===")")depth--;if(type[i]===":"&&depth===1&&colon<0)colon=i;i++;}
   if(depth||colon<0)throw Error("Unbalanced explicit binder");
   const ns=type.slice(start,colon).trim().split(/\s+/);if(ns.some(n=>!/^[A-Za-z_][A-Za-z0-9_]*$/.test(n)))throw Error("Unexpected explicit binder");names.push(...ns);
  }if(type[i]!==":")throw Error("Missing result separator");return names;
 }
 for(let i=0;i<pubs.length;i++){
  const d=pubs[i],n=namespace+"."+d[2],start=d.index+d[0].length,end=source.indexOf(":=",start);
  if(end<0||!examples[i])throw Error("Incomplete source/audit");
  const es=examples[i].index+examples[i][0].length,ee=audit.indexOf(":=",es);
  rawPublic[n]=source.slice(start,end);rawExpanded[n]=audit.slice(es,ee);fullPublic[n]=rawPublic[n].trim();fullExpanded[n]=rawExpanded[n].trim();
  order[n]=binders(rawPublic[n]);counts[n]=order[n].length;
  const next=i+1<examples.length?examples[i+1].index:audit.length;
  const body=audit.slice(ee,next).split(/^(?:#print|end\s)/m)[0].trim();
  const m=/^:=\s*(?:by\s+exact\s+)?([A-Za-z0-9_.]+)\s+([\s\S]*?)\s*$/.exec(body);
  if(!m)throw Error("Missing exact imported caller");
  calls[n]={endpoint:m[1],args:m[2].trim().split(/\s+/)};
 }
 return {namespace,blocks:zeroBranchBlocks(source),public_names:Object.keys(rawPublic),example_count:examples.length,
  full_public_types:fullPublic,full_expanded_types:fullExpanded,raw_public_types:rawPublic,raw_expanded_types:rawExpanded,
  argument_order:order,explicit_argument_counts:counts,calls,private_names:ds.filter(x=>x[1]).map(x=>x[2])};
}



function checkTask32Repair(input){
 const f=input.files,m=input.metadata,checks=[],test=(id,p)=>checks.push({id,passed:!!p}),eq=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
 const get=k=>{if(typeof f[k]!=="string")throw Error("Missing complete input "+k);return f[k];};
 const old=get("original/source.lean.txt"),now=get("current/sources/OneSixFourteenEightIncoming.lean.txt"),audit=get("original/audit.lean.txt"),copy=get("current/sources/ImportedAudit.lean.txt");
 const api=JSON.parse(get("current/API_BINDINGS.json")),oldApi=JSON.parse(get("original/API_BINDINGS.json")),delta=JSON.parse(get("current/REPAIR_DELTA.json")),status=JSON.parse(get("current/SOURCE_STATUS.json")),prior=JSON.parse(get("historical/COMBINED_REVIEW.json")),diagnostics=get("diagnostics/TASK32_DIAGNOSTICS.log");
 const ns="P196.Actual196NongrowthAdjacency.OneSixFourteenEightIncoming",ep=ns+".actual196_one_six_fourteen_eight_incoming",short="actual196_one_six_fourteen_eight_incoming";
 const a=extractNative119(now,copy,ns),b=extractNative119(old,audit,ns),before=b.blocks,after=a.blocks,frames=delta.frames;
 const pin=(v,p)=>v.bytes===p.bytes&&v.sha256===p.sha256&&v.git_blob===p.git_blob;
 const origin=(x,y)=>x.commit===y.commit&&x.path===y.path&&pin(x,y);
 const sig=x=>x.slice(0,x.indexOf(":= by"));
 test("Original source complete pin",pin(H(old),{bytes:11824,git_blob:"0ded8c1734865bb37c2f605b6be1944bf3539703",sha256:"2fae2788966dd2617bbf25264910b8db34cf8a13eede56b454663091228f59f4"}));
 test("Current source complete pin",pin(H(now),{bytes:11802,git_blob:"04b80df594d21453e6047582893df8c90b36e292",sha256:"a305d94ba689fe534120a93bfaa3c8d93e7ad3c98f17b64eef6ebfa9052fef98"}));
 test("Exact original audit literal",copy===audit&&pin(H(audit),{bytes:1600,git_blob:"d44353174588936cc99d38506d493617ea5d4842",sha256:"c98018c856b32dc1c9971845845299fe4a3379dbb85d8c47e332f8e59e519343"}));
 test("Saved diagnostic complete pin",pin(H(diagnostics),{bytes:5427,git_blob:"1b5e5c6358f777a4a706c37870731d82ad552043",sha256:"b2e75cce7bd9ec1f5977d7c88e86ef7d9d917530afdfaeaa009331109594490a"}));
 test("Saved bounded diagnostic at approved retired parent",m.diagnostic_origin.commit===m.approved_parent&&m.diagnostic_origin.path==="research/checkpoints/serotine95-task16-binary-retry-native-result-52229843513/TASK32_DIAGNOSTICS.log"&&origin(delta.diagnostic_origin,m.diagnostic_origin));
 const errors=[...diagnostics.matchAll(/OneSixFourteenEightIncoming\.lean:(\d+):(\d+): error: ([^\n]+)/g)].map(x=>({line:Number(x[1]),column:Number(x[2]),message:x[3]}));
 test("All seven measured error records retained",eq(errors.map(x=>[x.line,x.column]),[[126,33],[161,13],[167,3],[166,13],[257,8],[275,4],[281,2]]));
 test("Measured second scalar unused binder",errors[0].message==="unused variable "+String.fromCharCode(96)+"ha"+String.fromCharCode(96));
 test("Measured fourth scalar quotient goal",errors[1].message==="application type mismatch"&&diagnostics.includes("(9 + t) / 10 = 0 : Prop"));
 test("Measured unavailable tactic and width goal",errors[2].message==="unknown tactic"&&errors[3].message==="unsolved goals"&&diagnostics.includes("⊢ 6 ≤ W"));
 test("Both extra-tactic diagnostics",errors[4].message==="no goals to be solved"&&errors[5].message==="no goals to be solved");
 test("Measured final high carry equality",errors[6].message==="unsolved goals"&&diagnostics.includes("⊢ [carry q (W - 1), a, 1, 0, 0] = [1, a, 1, 0, 0]"));
 test("Failed original is not accepted axiom evidence",diagnostics.includes("sorryAx")&&delta.native_acceptance===false&&status.native_acceptance===false);
 const ids=["unused-second-carry-bound","retain-fourth-scalar-equalities","standard-width-case-split","remove-closed-low-third-decide","remove-closed-low-fourth-decide","explicit-same-carry-bridge"];
 test("Exactly six named frames",delta.frame_count===6&&frames.length===6&&eq(frames.map(x=>x.id),ids)&&new Set(frames.map(x=>x.id)).size===6);
 let forward=old;
 for(const frame of frames){
  test(frame.id+" exact unique forward match",frame.match_count===1&&forward.split(frame.before).length===2);
  test(frame.id+" complete before pin",pin(H(frame.before),frame.before_pin));
  test(frame.id+" complete after pin",pin(H(frame.after),frame.after_pin));
  forward=forward.replace(frame.before,frame.after);
 }
 test("Whole six-frame forward equals current",forward===now);
 let inverse=now;
 for(const frame of [...frames].reverse()){
  test(frame.id+" exact unique inverse match",inverse.split(frame.after).length===2);
  inverse=inverse.replace(frame.after,frame.before);
 }
 test("Whole six-frame inverse restores11824 bytes",inverse===old&&H(inverse).bytes===11824&&delta.full_inverse_recovers_original_bytes===11824);
 test("Exact source size delta minus22",H(now).bytes-H(old).bytes===-22);
 test("All14 declarations preserved in order",Object.keys(before).length===14&&eq(Object.keys(before),Object.keys(after)));
 test("All13 private declarations preserved",a.private_names.length===13&&eq(a.private_names,b.private_names));
 const changed=["one_six_second_scalar","one_six_fourteen_eight_fourth_scalar","one_six_fourteen_eight_width_six"];
 test("Exactly three changed private declarations",eq(a.private_names.filter(n=>before[n]!==after[n]),changed)&&eq(delta.changed_private_declarations,changed));
 const literal=a.private_names.filter(n=>before[n]===after[n]);
 test("Exactly ten other private declarations literal",literal.length===10&&eq(literal,delta.literal_private_declarations));
 for(const name of literal)test("Whole valid private declaration literal "+name,before[name]===after[name]);
 test("Second scalar exact underscore-only change",after.one_six_second_scalar===before.one_six_second_scalar.replace("(ha : a ≤ 1)","(_ha : a ≤ 1)"));
 test("Second scalar proof body remains literal",before.one_six_second_scalar.slice(before.one_six_second_scalar.indexOf(":= by"))===after.one_six_second_scalar.slice(after.one_six_second_scalar.indexOf(":= by")));
 const donor=zeroBranchBlocks(get("donor/OneSixHighThirdIncomingBound.lean.txt"));
 test("Second scalar matches current accepted donor source text",donor.one_six_second_scalar===after.one_six_second_scalar&&m.donor_origin.commit==="31142d47cb053264f0baf435107dcfe16ec932f3");
 test("Second scalar positional caller remains literal",old.includes("have hp1 := one_six_second_scalar (q 1) a b hx1 hab hbb hback1 he1")&&now.includes("have hp1 := one_six_second_scalar (q 1) a b hx1 hab hbb hback1 he1"));
 test("Fourth scalar statement and premise positions unchanged",sig(before.one_six_fourteen_eight_fourth_scalar).replace("(hx : x ≤ 18)","(_hx : x ≤ 18)").replace("(ht : t ≤ 1)","(_ht : t ≤ 1)")===sig(after.one_six_fourteen_eight_fourth_scalar));
 test("Fourth scalar retains all range propositions",after.one_six_fourteen_eight_fourth_scalar.includes("(_hx : x ≤ 18) (hc : c ≤ 1) (_ht : t ≤ 1)"));
 test("Fourth scalar explicit same quotient and emission",after.one_six_fourteen_eight_fourth_scalar.includes("(hback : c = (x+t)/10)")&&after.one_six_fourteen_eight_fourth_scalar.includes("(hemit : 8 = (x+1)%10+(18+c)%10)"));
 test("Fourth scalar exact non-substituting proof",after.one_six_fourteen_eight_fourth_scalar.slice(after.one_six_fourteen_eight_fourth_scalar.indexOf(":= by"))===":= by\n  have hrem : (18+c)%10 = 8+c := by omega\n  rw [hrem] at hemit\n  have hc0 : c = 0 := by omega\n  have hx9 : x = 9 := by omega\n  exact ⟨hx9,hc0,by omega⟩");
 test("Fourth scalar no ambiguous subst",!/\bsubst\b/.test(after.one_six_fourteen_eight_fourth_scalar));
 test("Fourth scalar caller remains literal",old.includes("(q 3) c t hx3 hcb htb hback3 he3")&&now.includes("(q 3) c t hx3 hcb htb hback3 he3"));
 test("Range hint qualification explicitly disclosed",delta.range_hint_qualification.includes("hx and ht are renamed _hx and _ht")&&delta.range_hint_qualification.includes("No linter or strict flag is disabled"));
 test("Width helper full statement literal",sig(before.one_six_fourteen_eight_width_six)===sig(after.one_six_fourteen_eight_width_six));
 test("Width helper uses standard exhaustive equality split",after.one_six_fourteen_eight_width_six.includes("  by_cases h5 : W = 5\n")&&!after.one_six_fourteen_eight_width_six.includes("by_contra"));
 test("Width helper reuses exact reflection",after.one_six_fourteen_eight_width_six.includes("have hsym := ha.2.2.2.1 1 (by omega)")&&after.one_six_fourteen_eight_width_six.includes("have hind : W-1-1 = 3 := by omega")&&after.one_six_fourteen_eight_width_six.includes("rw [hind,h1,h3] at hsym\n    omega\n  · omega"));
 test("First public fragment removes only extra decide",frames[3].before==="        rw [hx9,hl2,ha0]\n        decide"&&frames[3].after==="        rw [hx9,hl2,ha0]");
 test("Second public fragment removes only extra decide",frames[4].before==="    rw [hp3,hl3]\n    decide"&&frames[4].after==="    rw [hp3,hl3]");
 test("Third public fragment supplies existing definitional carry",frames[5].before==="    simp only [hg,hb1,hc0,ht0]"&&frames[5].after==="    simp only [show carry q (W-1) = 1 from hg,hb1,hc0,ht0]");
 test("Local q and hg definitions remain literal",before[short].includes("let q := columnSum p (W-1)")&&after[short].includes("let q := columnSum p (W-1)")&&before[short].includes("have hg : carry (columnSum p L) L = 1 := by")&&after[short].includes("have hg : carry (columnSum p L) L = 1 := by"));
 let publicInverse=after[short];for(const frame of frames.slice(3).reverse())publicInverse=publicInverse.replace(frame.after,frame.before);
 test("Public proof inverse changes exactly three fragments",publicInverse===before[short]&&delta.public_proof_fragment_changes===3);
 test("One public endpoint and imported example",eq(a.public_names,[ep])&&a.example_count===1&&api.full_endpoint_count===1&&api.full_type_count===1&&api.explicit_imported_types===1);
 for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"]){
  test("Current versus original actual "+key,eq(a[key],b[key]));
  test("Current published complete "+key,eq(a[key],api[key]));
  test("Original published complete "+key,eq(a[key],oldApi[key]));
  test("Historical genuine complete "+key,eq(a[key],prior[key]));
 }
 test("Full audit type byte-for-byte equality",a.full_public_types[ep]===a.full_expanded_types[ep]);
 test("Raw audit type byte-for-byte equality",a.raw_public_types[ep]===a.raw_expanded_types[ep]);
 test("Exact raw1154/full1148 bytes",H(a.raw_public_types[ep]).bytes===1154&&H(a.full_public_types[ep]).bytes===1148);
 test("Exact raw public pin retained",pin(H(a.raw_public_types[ep]),{bytes:1154,git_blob:"dd2653eca9c3fa50ab16bd20329f148f1d053cbe",sha256:"e45209fa6e5b1fddf69103a90292719127a56d98517a849da0c0744c2adadfa5"}));
 test("Nine explicit callers same order",a.explicit_argument_counts[ep]===9&&eq(a.argument_order[ep],["k","W","d","hcanon","hW","h0","h1","h2","h3"])&&eq(a.calls[ep].args,a.argument_order[ep])&&a.calls[ep].endpoint===ep);
 for(const needle of ["6 ≤ W ∧ 0 < k ∧ (k-1) < k","Canonical (orbit 196 (k-1)) p (W-1)","Admissible (W-1) (columnSum p (W-1))","nextWidth (columnSum p (W-1)) (W-1) = W","∀ i : Nat, i < W →","[10,5+9*a,18,9]","[0,1,a,1,1]","[1,a,1,0,0]"])test("Complete endpoint invariant "+needle,a.full_public_types[ep].includes(needle));
 const imports=s=>[...s.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]),prints=s=>[...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),options=s=>[...s.matchAll(/^set_option .+$/gm)].map(x=>x[0]);
 test("Only literal Foundation and Prefix imports",eq(imports(now),imports(old))&&eq(imports(now),["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"])&&eq(api.direct_imports,oldApi.dependencies.direct_imports));
 test("Strict source options literal",eq(options(now),options(old))&&now.includes("set_option autoImplicit false")&&now.includes("set_option Elab.async false")&&!/set_option\s+(?:warningAsError|linter\.\S+)\s+false/.test(now));
 test("Source axiom command literal",eq(prints(old),prints(now))&&eq(prints(now),[ep]));
 test("Imported audit axiom command literal",eq(prints(audit),prints(copy))&&eq(prints(copy),[ep]));
 test("No new proof escape axiom or unsafe definition",!/\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|unsafe)\b/m.test(now));
 test("No unavailable by_contra remains",!/\bby_contra\b/.test(now));
 test("Current source and audit metadata pins",eq(api.source,{file:"sources/OneSixFourteenEightIncoming.lean.txt",...H(now)})&&eq(api.audit,{file:"sources/ImportedAudit.lean.txt",...H(copy)}));
 test("Original source and audit authority exact",origin(delta.original_source,m.original_source_origin)&&origin(delta.original_audit,m.original_audit_origin)&&origin(api.audit_origin,m.original_audit_origin)&&api.audit_origin.commit==="a8b4023437003c7663f88c71febb2cac6802cf90");
 test("Original dependencies are explicitly historical",eq(api.historical_dependency_bindings,oldApi.dependencies)&&api.dependency_qualification.includes("historical")&&api.dependency_qualification.includes("No new import"));
 test("Historical50 review applies only to old source",prior.reviewed_commit===m.original_core&&prior.source_origin_commit===m.original_core&&prior.checks_passed===50&&prior.checks_failed===0&&status.historical_genuine.current_repair_approved===false&&status.historical_genuine.applies_to_source_commit===m.original_core);
 test("Current genuine and native explicitly pending",api.current_independent_source_api_review==="PENDING"&&status.independent_source_api_review==="PENDING"&&status.status==="SOURCE_ONLY_UNCOMPILED"&&api.native_acceptance===false&&status.native_acceptance===false&&m.current_genuine_review==="PENDING_ROOT");
 test("Limited scalar consultation is disclosed",delta.mathematical_consultation.agent==="/root/v1_minimal_review"&&delta.mathematical_consultation.independent_whole_source_review===false&&delta.mathematical_consultation.scope.includes("fourth scalar"));
 test("Current repair does not advertise Task32 acceptance",delta.measured_run.run_id===52229843513&&delta.measured_run.job_id===161514930156&&delta.measured_run.attempt===1&&delta.measured_run.task32==="COMPILE_FAILED"&&delta.measured_run.task33==="UNATTEMPTED");
 test("Accepted Task16 not rebuilt or changed here",delta.measured_run.task16==="ACCEPTED_BY_ROOT_FORMAL_RECEIPT_NO_REBUILD"&&status.operations.accepted_proof_replays===0);
 test("Actual core identity and sole approved inactive parent",m.source_core==="eb30f5992743926c18bac411658fece69b598a22"&&m.source_tree==="1bca51812369c872d1f5f8536e018b06b787dc37"&&m.source_commit_metadata.sha===m.source_core&&m.source_commit_metadata.tree.sha===m.source_tree&&eq(m.source_commit_metadata.parents.map(x=>x.sha),["5c7810f318212de6b41be858fc4132f6d1aca79e"]));
 test("Approved parent tree and delta binding",m.approved_parent_tree==="1f85a7e7cab9c07d2ec848832a34e52276c87c0c"&&delta.approved_inactive_parent===m.approved_parent&&delta.approved_inactive_parent_tree===m.approved_parent_tree);
 const expected=["API_BINDINGS.json","REPAIR_DELTA.json","SOURCE_STATUS.json","sources/ImportedAudit.lean.txt","sources/OneSixFourteenEightIncoming.lean.txt"].sort();
 test("Exactly five subject-only additions",m.actual_source_changes.length===5&&m.actual_source_changes.every(x=>x.status==="added"&&x.path.startsWith(m.source_prefix+"/"))&&eq(m.actual_source_changes.map(x=>x.path.slice(m.source_prefix.length+1)).sort(),expected));
 for(const row of m.actual_source_changes){const rel=row.path.slice(m.source_prefix.length+1);test("Actual source core Git leaf "+rel,H(get("current/"+rel)).git_blob===row.sha);}
 test("All source-only operation counters zero",Object.values(status.operations).every(x=>x===0)&&delta.measured_run.original_log_requests_by_this_author===0&&delta.measured_run.parser_invocations_by_this_author===0);
 test("Strict flags recorded without weakening",eq(delta.strict_flags_preserved,["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]));
 const failures=checks.filter(x=>!x.passed);
 return{schema:"p196-task32-measured-proof-author-checks-v1",status:failures.length?"FAIL":"AUTHOR_PASS_CURRENT_GENUINE_AND_NATIVE_PENDING",checks_passed:checks.length-failures.length,checks_failed:failures.length,checks,failures,
 scope:"Six reversible source frames, ten literal private declarations, complete endpoint and original audit preservation; saved diagnostic excerpt only. The checker does not execute Lean or prove native acceptance.",
 current_source:m.source_core,original_source:m.original_core,original_audit:m.original_audit_origin.commit,historical_genuine:{report:m.historical_genuine_origin.commit,final:m.historical_genuine_final,checks_passed:50,current_repair_approval:false},
 original_endpoint_requests:0,original_log_reacquisitions:0,parser_invocations:0,archive_requests:0,opaque_body_reads:0,native_processes:0,accepted_proof_replays:0,graph_census:0,ref_mutations:0,native_acceptance:false,original196_status:"UNDECIDED"};
}
module.exports={checkTask32Repair};
