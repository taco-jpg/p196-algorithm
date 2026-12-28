function declarations(s){const ms=[...s.matchAll(/^(private )?(theorem|def) ([A-Za-z0-9_]+)/gm)],out={};for(let i=0;i<ms.length;i++){const m=ms[i];let t=s.slice(m.index,i+1<ms.length?ms[i+1].index:undefined);const end=t.search(/\n(?:end |#print axioms )/);if(end>=0)t=t.slice(0,end);const doc=t.lastIndexOf("\n/--");if(doc>=0)t=t.slice(0,doc);out[m[3]]={name:m[3],private:!!m[1],body:t.trimEnd()};}return out;}
function rawType(d){const end=d.body.indexOf(":= by");if(end<0)throw Error(d.name);return d.body.slice(d.body.indexOf(d.name)+d.name.length,end);}
function explicitArgs(t){let i=0,out=[];while(i<t.length){while(/\s/.test(t[i]||"")&&i<t.length)i++;if(t[i]===":")break;if(t[i]!=="(")throw Error("binder");let j=i+1,n=1;while(j<t.length&&n){if(t[j]==="(")n++;if(t[j]===")")n--;j++;}const b=t.slice(i+1,j-1);out.push(...b.slice(0,b.indexOf(":")).trim().split(/\s+/));i=j;}return out;}
function auditExamples(s){const ms=[...s.matchAll(/^example(?=\s)/gm)];return ms.map((m,i)=>{const t=s.slice(m.index,i+1<ms.length?ms[i+1].index:undefined).split("\n#print ")[0],p=t.indexOf(":= by");return{raw:t.slice(7,p),call:t.slice(p+5).trim().replace(/^exact\s+/,"")};});}

function checkAuthor(I,H) {
  const checks=[],by=new Map(I.references.map(r=>[r.alias,r]));
  const text=k=>{const r=by.get(k);if(!r||typeof r.text!=="string")throw Error("Missing full input "+k);return r.text;};
  const json=k=>JSON.parse(text(k));
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const ck=(group,id,pass)=>checks.push({group,id,pass:!!pass});
  const S=text("core/sources/TenFourTwelveEighteenReturnFrontier.lean.txt"),A=text("core/sources/ImportedAudit.lean.txt");
  const D=declarations(S),U=declarations(text("utility_donor")),L=declarations(text("lower-donor")),E=auditExamples(A);
  const api=json("bound/API_BINDINGS.json"),draft=json("core/PUBLIC_TYPES.json"),binding=json("bound/binding/ACTUAL_SOURCE_BINDING.json");
  const ns=I.module,fullNames=I.expected_endpoints.map(n=>ns+"."+n);
  const has=(n,t)=>D[n]&&D[n].body.includes(t);
  for(const r of I.references)ck("whole-inputs",r.alias,eq(H(r.text),r.pin)&&typeof r.url==="string");
  ck("whole-inputs","ordinary boundary",I.scalar_programs_executed_by_reproducer===false&&I.native_processes===0&&I.old_proof_suite_executions===0);
  ck("source","48 complete declarations",Object.keys(D).length===48);
  ck("source","exact three public names",eq(Object.values(D).filter(x=>!x.private).map(x=>x.name),I.expected_endpoints));
  ck("source","strict options",S.includes("set_option autoImplicit false")&&S.includes("set_option Elab.async false"));
  ck("source","no proof holes or foreign tactics",!/\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(S));
  ck("source","exact imports",eq([...S.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction","P196.Actual196NongrowthAdjacency.TenFourTenGrowingSelection"]));
  ck("source","audit imports target only",eq([...A.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[ns]));
  ck("source","no native claim",S.includes("SOURCE_ONLY_UNCOMPILED")&&S.includes("No whole-family exclusion or P196 resolution"));
  ck("source","three expanded examples",E.length===3);
  for(let i=0;i<I.expected_endpoints.length;i++){
    const n=I.expected_endpoints[i],fq=fullNames[i],raw=rawType(D[n]),args=explicitArgs(raw);
    ck("api",n+":raw-source",api.raw_public_types[fq]===raw);
    ck("api",n+":raw-audit",api.raw_expanded_types[fq]===E[i].raw&&E[i].raw===raw);
    ck("api",n+":full-source",api.full_public_types[fq]===raw.trim());
    ck("api",n+":full-audit",api.full_expanded_types[fq]===E[i].raw.trim());
    ck("api",n+":draft-types",draft.raw_public_types[fq]===raw&&draft.raw_expanded_types[fq]===raw&&draft.full_public_types[fq]===raw.trim()&&draft.full_expanded_types[fq]===raw.trim());
    ck("api",n+":all-nine-callers",args.length===9&&api.explicit_argument_counts[fq]===9&&eq(api.argument_order[fq],args));
    ck("api",n+":exact-call",E[i].call===fq+" "+args.join(" ")&&api.audit_call_text[fq]===E[i].call);
    ck("api",n+":structured-call",eq(api.audit_callers[fq],{name:fq,args}));
    ck("api",n+":draft-call-equivalent",draft.audit_callers[fq]===E[i].call);
    ck("api",n+":source-print",S.split("#print axioms "+fq).length===2);
    ck("api",n+":audit-print",A.split("#print axioms "+fq).length===2);
    ck("api",n+":binding-four-maps",["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"].every(k=>binding.api_fields[k][fq]===api[k][fq]));
  }
  ck("api","exact raw byte lengths",eq(I.expected_endpoints.map(n=>H(rawType(D[n])).bytes),[1153,1043,3948]));
  ck("api","numeric three imported",api.explicit_imported_types===3&&api.full_type_count===3&&api.full_endpoint_count===3);
  ck("api","standard representation",api.source_review_representation==="standard-endpoint-maps-trimmed"&&api.explicit_imported_types_representation==="numeric-count");
  ck("api","exact endpoint set",eq(api.endpoints,fullNames)&&eq(api.source_axiom_commands,fullNames)&&eq(api.audit_axiom_commands,fullNames));
  for(const key of ["reviewed_commit","source_commit","source_origin_commit","source_origin","audit_origin_commit","audit_commit","audit_origin"])ck("origins",key,api[key]===I.source_core&&/^[0-9a-f]{40}$/.test(api[key]));
  for(const side of ["source","audit"]){
    const body=side==="source"?S:A,path=I.prefix+"/sources/"+(side==="source"?"TenFourTwelveEighteenReturnFrontier.lean.txt":"ImportedAudit.lean.txt"),pin=H(body);
    ck("origins",side+":complete",eq(api[side],{commit:I.source_core,path,...pin}));
    ck("origins",side+":strict-path",api[side+"_path"]===path&&api[side+"_origin_path"]===path);
    ck("origins",side+":strict-hash",api[side+"_sha256"]===pin.sha256&&api[side+"_git_blob"]===pin.git_blob);
    ck("origins",side+":binding",eq(binding[side],api[side]));
  }
  const meta=json("metadata/core-meta"),diff=json("metadata/core-diff"),bm=json("metadata/binding-meta"),bd=json("metadata/binding-diff");
  ck("actual-git","source actual commit/tree",meta.sha===I.source_core&&meta.tree.sha===I.source_tree);
  ck("actual-git","source actual sole parent",eq(meta.parents.map(x=>x.sha),[I.source_parent]));
  ck("actual-git","source exact nine ADD",diff.files.length===9&&diff.files.every(f=>f.status==="added")&&eq(diff.files.map(f=>f.filename).sort(),I.core_paths.map(p=>I.prefix+"/"+p).sort()));
  ck("actual-git","binding actual sole child",bm.sha===I.binding&&bm.tree.sha===I.binding_tree&&eq(bm.parents.map(x=>x.sha),[I.source_core]));
  ck("actual-git","binding two ADD only",bd.files.length===2&&bd.files.every(f=>f.status==="added")&&eq(bd.files.map(f=>f.filename).sort(),I.binding_paths.map(p=>I.prefix+"/"+p).sort()));
  const leaves=[...json("metadata/core-dir"),...json("metadata/sources-dir")];
  for(const path of I.core_paths){
    const body=text("core/"+path),pin=H(body),actual=leaves.find(x=>x.path===I.prefix+"/"+path),bound=binding.actual_git_leaves.find(x=>x.path===I.prefix+"/"+path),changed=diff.files.find(x=>x.filename===I.prefix+"/"+path);
    ck("actual-git",path+":actual leaf",actual&&actual.type==="file"&&actual.sha===pin.git_blob&&actual.size===pin.bytes);
    ck("actual-git",path+":full read",bound&&eq(bound.whole_read_pin,pin)&&bound.git_blob===pin.git_blob&&bound.bytes===pin.bytes);
    ck("actual-git",path+":commit diff",changed&&changed.sha===pin.git_blob&&changed.status==="added");
  }
  ck("actual-git","binding root identity",binding.source_core===I.source_core&&binding.source_tree===I.source_tree&&eq(binding.source_parents,[I.source_parent]));
  ck("actual-git","current source/audit unchanged",binding.source_audit_unchanged===true&&binding.native_processes===0&&binding.original_requests===0&&binding.ref_mutations===0);
  const donors=json("core/DONOR_BINDINGS.json"),deps=json("core/DEPENDENCY_BINDINGS.json");
  ck("donors","19 complete literal declarations",donors.declaration_count===19&&donors.declarations.length===19);
  for(const r of donors.declarations){
    const prior=r.origin.commit==="0fa695873d27f422464695855f199a0affdf4b90"?L:U,ref=r.origin.commit==="0fa695873d27f422464695855f199a0affdf4b90"?by.get("lower-donor"):by.get("utility_donor");
    ck("donors",r.name+":whole declaration",D[r.name]&&prior[r.name]&&D[r.name].body===prior[r.name].body);
    ck("donors",r.name+":declaration pin",D[r.name]&&eq(H(D[r.name].body),r.whole_declaration_pin));
    ck("donors",r.name+":origin pin",r.origin.git_blob===ref.pin.git_blob&&r.origin.sha256===ref.pin.sha256&&r.origin.bytes===ref.pin.bytes);
  }
  ck("donors","accepted binary split retained",D.two_eleven_growing_second_scalar.body===U.two_eleven_growing_second_scalar.body&&has("two_eleven_growing_second_scalar","have haCases"));
  ck("donors","accepted actual width bound retained",has("canonical_clock_width_upper","2*W ≤ k+7"));
  const accepted=json("utility-acceptance");
  ck("donors","saved actual Task42 acceptance only",accepted.transcript_valid===true&&accepted.accepted_module_count===1&&accepted.accepted_endpoint_count===8&&accepted.verified_accepted_modules.includes("P196.Actual196NongrowthAdjacency.OneFiveThirteenNineReturnFrontier"));
  const g=json("lower-genuine"),lo="P196.Actual196NongrowthAdjacency.TenFourTenGrowingSelection.actual196_one_five_eleven_fourth_ge_six";
  ck("dependency","exact genuine source",g.source.commit==="0fa695873d27f422464695855f199a0affdf4b90"&&g.source.git_blob===H(text("lower-donor")).git_blob&&g.source.sha256===H(text("lower-donor")).sha256);
  ck("dependency","source-only lower-bound status",g.status==="SOURCE_API_PASS_NATIVE_PENDING"&&g.native_acceptance===false&&deps.direct_source_only_supplier.status===g.status);
  ck("dependency","complete consumed lower API",g.full_public_types[lo]===rawType(L.actual196_one_five_eleven_fourth_ge_six).trim());
  ck("dependency","actual same R application",has("actual196_ten_four_twelve_eighteen_four_predecessors","TenFourTenGrowingSelection.actual196_one_five_eleven_fourth_ge_six\n      (k-3) W r hcanR hW hcolsR.1 hcolsR.2.1 hcolsR.2.2.1"));
  ck("dependency","fourth4 discarded only after actual bound",has("actual196_ten_four_twelve_eighteen_four_predecessors","selected_fourth e f he hf hfe hmin"));
  ck("dependency","no supplier promotion",api.dependent_supplier_native_pending===true&&api.native_acceptance===false);
  const checksByDecl={
    one_five_eleven_growing_prefix:["one_five_second_scalar","one_five_eleven_third_scalar","a = (p 1+b)/10","b = (p 2+c)/10","one_five_eleven_low_quotients","rfl,rfl,rfl,rfl"],
    one_five_eleven_nine_fourth_scalar:["9 = (x+b)%10+(7+9*b+c)%10","x = 2+9*c ∧ (x+b)/10 = c","have hb01","have hc01"],
    one_five_eleven_six_fourth_scalar:["6 = (x+b)%10+(7+9*b+c)%10","b = 1 ∧ c = 0 ∧ t = 0 ∧ x = 9 ∧ (x+b)/10 = 1"],
    ten_four_twelve_third_scalar:["12 = (x+1)%10+(14+a)%10","x = 7+9*a","have ha01"],
    ten_four_twelve_eighteen_forces_nongrowing:["by_cases hng","apply False.elim","growing_ten_four_second_scalar","ten_four_twelve_third_scalar","seven_reflected_upper","Nat.mod_lt"],
    incoming_ten_four_twelve_eighteen_profile:["[5,2,6,9]","[0,0,0,0,0]","five_two_six_nine_width","ng_zero_zero _ 18"],
    incoming_five_two_six_nine_profile:["five_two_forces_nongrowing","[2,11,2,9+5*e]","[0,0,1,0,e]","[0,1,0,1,1]","ng_zero_one_nine"],
    incoming_two_eleven_two_nine_fourteen_profile:["two_eleven_small_third_forces_nongrowing p L 2","[1,5,11,4+5*f+2*e]","[0,0,0,1,f]","[0,0,1,0,e]","ng_one_zero_nine_fourteen"],
    selected_fourth:["6 ≤ 4+5*f+2*e","f = 1-e ∧ 4+5*f+2*e = 9-3*e"],
    five_two_six_nine_width:["L = 4 ∨ L = 5 ∨ L = 6 ∨ L = 7","ha.2.2.2.1 0","ha.2.2.2.1 1","ha.2.2.2.1 2","ha.2.2.2.2 3"],
    selected_middle_width:["carry p 4 = 1-e","carry p (L-4) = e","have hi : L-4 = 4","rw [hi,hl] at hh"],
    one_five_eleven_nine_physical:["[10,4+9*a,7+9*b,2+9*c]","[0,1,a,b,c]","[1,a,b,c,t]","L = 7 → c = 0 ∧ t = b","L = 8 → c = t"],
    one_five_eleven_six_physical:["[10,4+9*a,16,9]","[0,1,a,1,1]","[1,a,1,0,0]","L = 4 ∨ L = 5 ∨ L = 6 ∨ L = 7 ∨ L = 8","rw [hind,hl4] at hht'"],
    fourth_clock_thirteen:["8 ≤ L","2*L ≤ (k-4)+7","13 ≤ k"],
    fourth_clock_fifteen:["9 ≤ L","2*L ≤ (k-4)+7","15 ≤ k"]
  };
  for(const [n,tokens] of Object.entries(checksByDecl))for(const t of tokens)ck("current-source-obligations",n+":"+t,has(n,t));
  const main="actual196_ten_four_twelve_eighteen_four_predecessors",mainRaw=rawType(D[main]);
  for(let i=0;i<I.expected_main_fields.length;i++)ck("same-history","complete field "+i,mainRaw.includes(I.expected_main_fields[i]));
  for(const [w,k] of [["p",1],["q",2],["r",3],["s",4]])ck("same-history",w+":canonical clock",mainRaw.includes("Canonical (orbit 196 (k-"+k+")) "+w));
  for(const [from,to,width] of [["p","d","W"],["q","p","W"],["r","q","W"],["s","r","L"]])ck("same-history",from+"->"+to+":full join",mainRaw.includes("nextColumns (columnSum "+from+" "+width+") "+width+" i = columnSum "+to+" W i"));
  ck("same-history","all eight positive/strict clock facts",mainRaw.includes("0 < k ∧ 0 < k-1 ∧ 0 < k-2 ∧ 0 < k-3")&&mainRaw.includes("k-1 < k ∧ k-2 < k-1 ∧ k-3 < k-2 ∧ k-4 < k-3"));
  ck("same-history","both branch introductions",has(main,"Or.inl ⟨he0")&&has(main,"Or.inr ⟨he1"));
  ck("same-history","both actual suppliers",has(main,"actual196_one_five_eleven_nine_incoming (k-3) W r hcanR hW")&&has(main,"actual196_one_five_eleven_six_incoming (k-3) W r hcanR hW"));
  ck("same-history","same S width bound",has(main,"canonical_clock_width_upper (k-4) L s hcanS"));
  ck("same-history","closed width arguments",has(main,"predecessor_width_eight L W hW9 hLW")&&!has(main,"hcanR (by omega)"));
  ck("same-history","no detached canonical choice",!has(main,"canonical_exists")&&!has(main,"Classical.choose"));
  const diag=json("core/DIAGNOSTIC_CUSTODY.json"),scope=json("core/SCOPE_DEDUP.json"),status=json("core/CHECKPOINT.json");
  ck("saved-evidence","seven original targets, zero reruns",diag.existing_target_enumerations===7&&diag.existing_program_executions_by_this_author===0&&diag.new_scalar_enumerations===0);
  for(const f of diag.files){const name=f.path.split("/").at(-1),r=by.get("saved-diagnostic/"+name);ck("saved-evidence",name+":exact authority",r&&r.commit===f.commit&&r.path===f.path&&r.pin.sha256===f.sha256&&r.pin.git_blob===f.git_blob&&r.pin.bytes===f.bytes);}
  ck("saved-evidence","all saved diagnostics held",text("saved-diagnostic/incoming_diagnostic.js").length>1000&&json("saved-diagnostic/LOCAL_DIAGNOSTIC.json")!==null);
  ck("saved-evidence","not an orbit exclusion",diag.limitation.includes("does not exclude both")&&diag.surviving_terminal_branches.length===2);
  ck("scope","native and genuine pending",status.status==="SOURCE_ONLY_UNCOMPILED"&&status.native_processes===0&&binding.source_genuine_review_pending===true);
  ck("scope","Root consultation explicit",scope.consultation.includes("Root supplied")&&scope.ownership.includes("transfer"));
  ck("scope","exact owned issue",scope.owned_comment===8154672475&&json("dedup/claim-actual").body.includes("Active transferred source-only lane: actual [10,4,12,18]"));
  ck("scope","fresh exact code search",json("dedup/code-name").total_count===0);
  ck("scope","one existing historical issue",json("dedup/issue-exact").total_count===1&&scope.dedup.issue_result===505);
  ck("scope","latest32 comments held",json("dedup/comments").length===32&&scope.dedup.competing_claim_found===false);
  ck("scope","current fixed cohort unchanged",scope.excluded_scopes.includes("Current fixed native cohort"));
  const failures=checks.filter(x=>!x.pass),groups={};
  for(const c of checks){groups[c.group]??={passed:0,failed:0};groups[c.group][c.pass?"passed":"failed"]++;}
  return {schema:"p196-ten-four-twelve-eighteen-author-checks-v1",status:failures.length?"AUTHOR_CHECKS_FAILED":"AUTHOR_SOURCE_API_PASS_NATIVE_PENDING",source_core:I.source_core,binding:I.binding,checks_passed:checks.length-failures.length,checks_failed:failures.length,groups,checks,reference_count:I.references.length,reference_bytes:I.references.reduce((n,r)=>n+r.pin.bytes,0),native_processes:0,old_proof_suite_executions:0,scalar_diagnostic_reexecutions:0,new_scalar_enumerations:0,original_requests:0,parser_invocations:0,archive_requests:0,opaque_body_reads:0,ref_mutations:0,workflow_mutations:0};
}
