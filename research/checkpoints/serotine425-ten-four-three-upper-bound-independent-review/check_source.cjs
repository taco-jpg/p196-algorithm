"use strict";
function canon(v){return Array.isArray(v)?v.map(canon):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v;}
function same(a,b){return JSON.stringify(canon(a))===JSON.stringify(canon(b));}
function pinEq(a,b){return ["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);}
function declarations(s){
 const d=[...s.matchAll(/^(private )?(theorem|def|abbrev) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)];
 return d.map((m,i)=>{let text=s.slice(m.index,i+1<d.length?d[i+1].index:s.length);
  text=text.split(/^#print axioms/m)[0].split(/^end /m)[0].replace(/\n\/--[\s\S]*?-\/\s*$/,"").trimEnd();
  return {name:m[3],private:!!m[1],kind:m[2],text,index:m.index,line:s.slice(0,m.index).split("\n").length};});
}
function extract(source,audit,module){
 const ds=declarations(source),ps=ds.filter(d=>!d.private),ex=[...audit.matchAll(/^example\b/gm)];
 const r={endpoints:ps.map(d=>module+"."+d.name),full_public_types:{},full_expanded_types:{},raw_public_types:{},raw_expanded_types:{},argument_order:{},explicit_argument_counts:{},calls:{},declarations:ds};
 function args(t){let i=0,ns=[];while(i<t.length){while(/\s/.test(t[i]||"")&&i<t.length)i++;if(t[i]!=="(")break;let st=++i,dep=1,col=-1;
   for(;i<t.length&&dep;i++){if(t[i]==="(")dep++;if(t[i]===")")dep--;if(t[i]===":"&&dep===1&&col<0)col=i;}
   if(dep||col<0)throw Error("Malformed binder");ns.push(...t.slice(st,col).trim().split(/\s+/));}
  if(t[i]!==":")throw Error("Missing result colon");return ns;}
 if(ex.length!==ps.length)throw Error("Imported example count");
 for(let i=0;i<ps.length;i++){const d=ps[i],name=r.endpoints[i],at=d.text.indexOf(d.name)+d.name.length,end=d.text.indexOf(":=",at);
  const es=ex[i].index+ex[i][0].length,ee=audit.indexOf(":=",es),next=i+1<ex.length?ex[i+1].index:audit.length;
  r.raw_public_types[name]=d.text.slice(at,end);r.raw_expanded_types[name]=audit.slice(es,ee);
  r.full_public_types[name]=r.raw_public_types[name].trim();r.full_expanded_types[name]=r.raw_expanded_types[name].trim();
  r.argument_order[name]=args(r.raw_public_types[name]);r.explicit_argument_counts[name]=r.argument_order[name].length;
  const body=audit.slice(ee,next).split(/^#print axioms/m)[0].trim();
  const c=/^:=\s*by\s+exact\s+([A-Za-z0-9_.]+)\s+([\s\S]+)$/.exec(body);
  if(!c)throw Error("Missing exact full imported caller");r.calls[name]={name:c[1],args:c[2].trim().split(/\s+/)};
 }
 return r;
}


function run(input,H){
 const C=[],ck=(name,ok)=>C.push({name,pass:!!ok}),R=Object.fromEntries(input.references.map(r=>[r.key,r])),T=k=>R[k].content,J=k=>JSON.parse(T(k));
 const source=T("current:sources/TenFourThreeUpperBoundSelection.lean.txt"),audit=T("current:sources/ImportedAudit.lean.txt"),status=J("current:SOURCE_STATUS.json"),ext=J("current:TYPE_EXTENSION.json");
 const module="P196.Actual196NongrowthAdjacency.TenFourThreeUpperBoundSelection",x=extract(source,audit,module),cur=x.declarations,old=declarations(T("accepted:source")),growth=declarations(T("growth:source"));
 const parent=extract(T("parent:source"),T("parent:audit"),"P196.Actual196NongrowthAdjacency.TwoTenFifteenFourLowSecondSelection"),parentReview=J("parent:genuine"),growthReview=J("growth:genuine");
 for(const r of input.references)ck("whole immutable ordinary reference "+r.key,r.complete===true&&pinEq(H(r.content),r.hash));
 ck("core exact source pin",pinEq(H(source),status.source_pin)&&H(source).git_blob==="13b8681c00dce68d93b8892aeb7565061dc386c5");
 ck("core exact audit pin",pinEq(H(audit),status.audit_pin)&&H(audit).git_blob==="3aee8a92d4b3260b1bdd17afd5fc58491e2eb3b2");
 ck("only direct c740 import",same([...source.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),["P196.Actual196NongrowthAdjacency.TwoTenFifteenFourLowSecondSelection"]));
 ck("full imported audit target",audit.startsWith("import "+module+"\n"));
 ck("eighteen whole declarations",cur.length===18&&cur.filter(d=>d.private).length===15&&cur.filter(d=>!d.private).length===3);
 const names=["NgCell","ng_cell","GrowingHead","growing_head","growing_emission","same_canonical_columns","actual_predecessor","canonical_clock_width_upper","actual_positive_clock","high_transition","ng_zero_zero","growing_ten_four_second_scalar"];
 for(const n of names)ck("literal accepted utility "+n,cur.find(d=>d.name===n)?.text===old.find(d=>d.name===n)?.text);
 ck("literal source-reviewed growth exclusion",cur.find(d=>d.name==="ten_four_three_forces_nongrowing")?.text===growth.find(d=>d.name==="ten_four_three_forces_nongrowing")?.text);
 const accepted=J("accepted:record");
 ck("accepted exact donor source binding",JSON.stringify(accepted).includes(H(T("accepted:source")).sha256)&&JSON.stringify(accepted).includes("STANDALONE_ACCEPTED_MODULE"));
 ck("prior growth genuine exact source",growthReview.status==="SOURCE_API_PASS_NATIVE_PENDING"&&growthReview.source_origin===R["growth:source"].ref&&growthReview.checks_failed===0);
 ck("prior parent genuine exact source",parentReview.status==="SOURCE_API_PASS_NATIVE_PENDING"&&parentReview.source_origin===R["parent:source"].ref&&parentReview.audit_origin===R["parent:audit"].ref&&parentReview.checks_failed===0);
 for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])ck("complete immediate parent "+key,same(parent[key],parentReview[key]));
 ck("three exact endpoint names",same(x.endpoints,status.endpoints));
 ck("all full source/audit type bytes",same(x.raw_public_types,x.raw_expanded_types)&&same(x.full_public_types,x.full_expanded_types));
 ck("raw UTF8 sizes197/212/1946",same(x.endpoints.map(n=>H(x.raw_public_types[n]).bytes),[197,212,1946]));
 ck("complete7/8/9 callers",same(x.endpoints.map(n=>x.explicit_argument_counts[n]),[7,8,9]));
 for(const ep of x.endpoints)ck("exact whole imported caller "+ep,x.calls[ep].name===ep&&same(x.calls[ep].args,x.argument_order[ep]));
 const prints=s=>[...s.matchAll(/^#print axioms (\S+)/gm)].map(m=>m[1]);
 ck("all source axiom prints",same(prints(source),x.endpoints));ck("all audit axiom prints",same(prints(audit),x.endpoints));
 ck("physical width boundary4",x.raw_public_types[x.endpoints[0]].includes("(hL : 4 ≤ L)")&&!x.raw_public_types[x.endpoints[0]].includes("Canonical"));
 ck("actual width boundary5",x.raw_public_types[x.endpoints[1]].includes("(hW : 5 ≤ W)")&&x.raw_public_types[x.endpoints[1]].includes("Canonical (orbit 196 k) d W"));
 const scalar=cur.find(d=>d.name==="ng_zero_one_emission_le_seventeen").text;
 ck("full NgCell scalar statement",scalar.includes("(h : NgCell x 0 1 y a b) : y ≤ 17"));
 ck("named free-bit split",scalar.includes("have haCases : a = 0 ∨ a = 1 := by omega")&&scalar.includes("rcases haCases with ha0 | ha1")&&!scalar.includes("rfl | rfl")&&!scalar.includes("let "));
 const phys=cur.find(d=>d.name==="admissible_ten_four_three_fourth_le_seventeen").text;
 ck("reuse exact growth exclusion",phys.includes("ten_four_three_forces_nongrowing p L ha hL h0 h1 h2"));
 for(const [i,y]of [[0,10],[1,4],[2,3]])ck("retained low/high zero transition "+i,phys.includes("ng_cell p L "+i+" 0 0 "+y));
 ck("terminal incoming carries0/1",phys.includes("ng_cell p L 3 0 1 (nextColumns p L 3)")&&phys.includes("ha (by omega) hng hl3 hh3' rfl"));
 ck("both outgoing fourth carries retained",phys.includes("(carry p 4) (carry p (L-4)) at hc3")&&phys.includes("ng_zero_one_emission_le_seventeen _ _ _ _ hc3"));
 ck("no fixed fourth premise",!x.raw_public_types[x.endpoints[0]].includes("h3"));
 const actual=cur.find(d=>d.name==="actual196_ten_four_three_fourth_le_seventeen").text;
 ck("SAME actual predecessor",actual.includes("obtain ⟨p,L,hp,ha,hL,hnext,hjoin⟩ := actual_predecessor"));
 ck("actual positive clock derived",actual.includes("(actual_positive_clock k W d hcanon hW) hcanon hW"));
 for(const i of [0,1,2])ck("actual full join column "+i,actual.includes("((hjoin "+i+" (by omega)).trans h"+i+")"));
 ck("actual full join fourth",actual.includes("rw [hjoin 3 (by omega)] at hbound"));
 const pr=parent.raw_public_types[parent.endpoints[0]],nr=x.raw_public_types[x.endpoints[2]],guard=" ∧ (a = 0 → b = 1)";
 ck("whole parent type exact",ext.parent_raw===pr&&ext.parent_theorem===parent.endpoints[0]&&H(pr).bytes===1924);
 ck("whole current extended type exact",ext.new_raw===nr&&ext.new_theorem===x.endpoints[2]);
 ck("exact22-byte forward and inverse type",pr.trimEnd()+guard+" "===nr&&nr.replace(guard,"")===pr&&H(nr).bytes-H(pr).bytes===22&&ext.raw_added_bytes===22);
 const final=cur.find(d=>d.name==="actual196_two_ten_fifteen_four_low_second_full_selection").text;
 const namesOf=s=>s.replace(/\s+/g,"").split(",");
 const before=namesOf(/obtain ⟨([\s\S]*?)⟩ :=\n    TwoTenFifteenFourLowSecondSelection/.exec(final)[1]);
 const after=namesOf(/  exact ⟨([\s\S]*?)⟩\s*$/.exec(final)[1]);
 ck("all38 parent fields preserved",before.length===38&&after.length===39&&same(after.slice(0,-1),before)&&after.at(-1)==="hselectb");
 ck("complete original parent caller",final.includes("k W d hcanon hW h0 h1 h2 h3"));
 ck("existing a0c1 retained and used",final.includes("have hc1 := hselectc ha0")&&after.includes("hselectc"));
 ck("same q canonical clock used",final.includes("((k-1)-1) L q hcanQ (Nat.le_trans (by decide : 5 ≤ 7) hL7)"));
 ck("same q exact head/second/third",final.includes("hq.1 hq.2.1 hq.2.2.1"));
 ck("same q fourth18 contradiction",final.includes("have hbad : 18 ≤ 17 := by simpa only [hq.2.2.2] using hbound")&&final.includes("(by decide : ¬ (18 ≤ 17)) hbad"));
 ck("retained L7 and L8 carry boundaries",nr.includes("(L = 7 → c = 1 ∧ t = b)")&&nr.includes("(L = 8 → c = t)"));
 ck("a1 branch remains",nr.includes("(a = 0 → b = 1)")&&!nr.includes("a = 0 ∨")&&!nr.includes("a = 0 ∧"));
 const bit=cur.find(d=>d.name==="low_second_middle_bit").text;
 ck("binary b selection keeps guard",bit.includes("(a b : Nat) (hb : b ≤ 1)")&&bit.includes("(hcut : a = 0 → b = 0 → False)")&&bit.includes("a = 0 → b = 1"));
 ck("only two new private declarations",same(cur.filter(d=>d.private&&!names.includes(d.name)&&d.name!=="ten_four_three_forces_nongrowing").map(d=>d.name),["ng_zero_one_emission_le_seventeen","low_second_middle_bit"]));
 ck("no placeholder or unavailable tactic",!/\b(sorry|admit|native_decide|by_contra|norm_num)\b|^\s*axiom\s/m.test(source));
 ck("same Lean options",["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"].every(s=>source.includes("set_option "+s)&&audit.includes("set_option "+s)));
 ck("source-only/native pending",status.status==="SOURCE_ONLY_UNCOMPILED"&&status.native_acceptance===false&&status.lean_executions===0);
 const api=J("author:API_BINDINGS.json"),binding=J("author:ACTUAL_SOURCE_BINDING.json"),deps=J("author:DEPENDENCY_BINDING.json");
 ck("current actual source/audit aliases",api.source_origin===input.source_commit&&api.audit_origin===input.source_commit&&binding.reviewed_commit===input.source_commit);
 ck("current actual source/audit leaf pins",pinEq(api.source,H(source))&&pinEq(api.audit,H(audit))&&pinEq(binding.source,H(source))&&pinEq(binding.audit,H(audit)));
 for(const key of ["endpoints","full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts","calls"])ck("current full author API "+key,same(x[key],api[key]));
 ck("numeric explicit imported count",api.explicit_imported_types===3);
 for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])ck("actual binding full map "+key,same(x[key],binding[key]));
 ck("current dependency direct import",same(deps.direct_imports,api.imports));

 const ge=input.git_evidence,prefix="research/checkpoints/actual196-ten-four-three-upper-bound-selection/";
 const core=input.source_commit,bound="4d92cde5915b754d578c6b3b775a8e39458660a5",author="db5f7286a5942cc27422ce6cf77a2f495ae8e9d6",fin="60d188ca2f98dd2bb92b45b5fa6e6a7b1589b213";
 ck("actual source Git commit and tree",ge.commits[core].sha===core&&ge.commits[core].tree.sha==="3c384e164e1b94b67ad95ed393a8b9986d4e26cc");
 ck("actual source parent",same(ge.commits[core].parents.map(v=>v.sha),["ea3bfe7b1c0b83da11a84f6a5352f38c46600261"]));
 for(const [c,p]of [[bound,core],[author,bound],[fin,author]])ck("actual sole documentary parent "+c,same(ge.commits[c].parents.map(v=>v.sha),[p]));
 ck("actual source subtree",ge.core_path.leaf.sha==="8ad9b72747e761afc51423163e9d0279fec8b22c");
 ck("actual current source leaf",ge.source_tree.truncated===false&&ge.source_tree.tree.some(v=>v.path==="TenFourThreeUpperBoundSelection.lean.txt"&&v.sha===H(source).git_blob&&v.size===H(source).bytes));
 ck("actual current audit leaf",ge.source_tree.tree.some(v=>v.path==="ImportedAudit.lean.txt"&&v.sha===H(audit).git_blob&&v.size===H(audit).bytes));
 for(const [c,n]of [[core,6],[bound,3],[author,6]])ck("exact candidate add-only stage "+c,ge.diffs[c].length===n&&ge.diffs[c].every(v=>v.status==="ADD"&&v.path.startsWith(prefix)));
 const fd=ge.diffs[fin],own=fd.filter(v=>v.path.startsWith(prefix)),graftPrefix="research/checkpoints/serotine95-receive-four-clock-repair-original/control-reviews/serotine425/";
 ck("final candidate receipt-only addition",own.length===1&&own[0].status==="ADD"&&own[0].path===prefix+"PUBLICATION_READBACK.json");
 ck("final disclosed twelve-file receiver-control graft",fd.length===13&&fd.filter(v=>!v.path.startsWith(prefix)).every(v=>v.status==="ADD"&&v.path.startsWith(graftPrefix)));
 ck("receiver-control graft exact previously sealed subtree",ge.receiver_control_graft.leaf.sha===ge.expected_receiver_review_subtree&&ge.expected_receiver_review_subtree==="3e305b746841c1c08afab666e55befd7b5ccc26b");
 ck("actual author final candidate subtree",ge.final_path.leaf.sha==="817aec915559c323db2edf4be34c61fe9543daf8");
 const ar=J("author:AUTHOR_REPORT.json"),ac=J("author:CHECKS.json");
 ck("author64 is separately attributed",ar.checks_passed===64&&ar.checks_failed===0&&ac.passed===64&&ac.failed===0&&ar.native_acceptance===false);
 ck("current literal strict adapter preserved",T("adapter:source_review_contract.py").includes('STANDARD = "p196-independent-source-api-review-v1"')&&T("adapter:source_review_contract.py").includes('entry["path"] == target[role + "_origin_path"]'));

 return {schema:"p196-ten-four-three-upper-bound-independent-source-checks-v1",status:C.every(x=>x.pass)?"SOURCE_API_PASS_NATIVE_PENDING":"FAIL",checks_passed:C.filter(x=>x.pass).length,checks_failed:C.filter(x=>!x.pass).length,checks:C,source_commit:input.source_commit,whole_ordinary_references:input.references.length,lean_executions:0,scalar_census_executions:0,prior_suite_replays:0,original_requests:0,parser_invocations:0,archive_requests:0,opaque_body_reads:0,ref_mutations:0};
}

function checkReport(report,input,H){
 const C=[],ck=(name,ok)=>C.push({name,pass:!!ok}),R=Object.fromEntries(input.references.map(r=>[r.key,r]));
 const src=R["current:sources/TenFourThreeUpperBoundSelection.lean.txt"],aud=R["current:sources/ImportedAudit.lean.txt"];
 const module="P196.Actual196NongrowthAdjacency.TenFourThreeUpperBoundSelection",x=extract(src.content,aud.content,module);
 ck("strict standard schema",report.schema==="p196-independent-source-api-review-v1");
 ck("current source-only status",report.status==="SOURCE_API_PASS_NATIVE_PENDING"&&report.checks_failed===0&&report.native_acceptance===false);
 ck("actual reviewed snapshot",report.reviewed_commit===input.source_commit&&report.reviewed_tree===input.git_evidence.commits[input.source_commit].tree.sha);
 ck("module and every endpoint",report.module===module&&same(report.endpoints,x.endpoints));
 for(const [role,r]of [["source",src],["audit",aud]]){
  const aliases=role==="source"?["source_origin_commit","source_snapshot","source_origin"]:["audit_origin_commit","audit_snapshot","audit_origin"];
  const vals=aliases.filter(k=>k in report).map(k=>report[k]);
  ck(role+" exact commit-string aliases",vals.length>0&&vals.every(v=>typeof v==="string"&&v===r.ref)&&report[role].commit===r.ref);
  ck(role+" exact complete path/pin",report[role].path===r.path&&pinEq(report[role],H(r.content)));
  ck(role+" all declared Git aliases",["git_blob","git_blob_sha1"].filter(k=>k in report[role]).every(k=>report[role][k]===r.hash.git_blob));
 }
 ck("current trimmed map representation",report.source_review_representation==="standard-endpoint-maps-trimmed");
 for(const k of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])ck("complete report "+k,same(report[k],x[k]));
 ck("numeric explicit imported count",typeof report.explicit_imported_types==="number"&&report.explicit_imported_types===3);
 ck("full endpoint counts",report.full_type_count===3&&report.full_endpoint_count===3);
 ck("source/audit full equality",report.full_expanded_audit_matches_public_type_byte_for_byte===true&&same(x.raw_public_types,x.raw_expanded_types));
 ck("complete imported callers",same(report.audit_callers,x.endpoints.map(n=>x.calls[n])));
 ck("all source axiom commands",same(report.source_axiom_commands,x.endpoints));
 ck("all audit axiom commands",same(report.audit_axiom_commands,x.endpoints));
 ck("no blockers and no candidate repair",same(report.blockers,[])&&report.source_correction_requested===false);
 ck("full source/API read scope",report.whole_source_and_audit_read===true&&report.complete_public_proofs_read===true&&report.private_theorem_bodies_read===15&&report.actual_source_and_audit_leaves_verified===true);
 ck("no native or axiom admission",report.native_acceptance===false&&report.lean_parse_verified===false&&report.kernel_verified===false&&report.observed_axioms===null);
 ck("qualified prior authorship",report.reviewer_qualification.prior_parent_authorship===true&&report.reviewer_qualification.prior_growth_helper_authorship===true&&report.reviewer_qualification.new_root_source_authorship===false);
 ck("exact whole reference count",report.whole_ordinary_reference_count===input.references.length&&report.whole_ordinary_reference_bytes===input.references.reduce((n,r)=>n+r.hash.bytes,0));
 ck("author count separate",report.author_checks_attributed.source===64&&report.author_checks_attributed.returned===64&&report.author_checks_replayed===0);
 ck("findings nonempty and count exact",report.findings.length>=10&&report.findings_count===report.findings.length);
 ck("P196 remains undecided",report.original196_status==="UNRESOLVED");
 for(const k of ["new_scalar_diagnostic_executions","original_requests","original_parser_invocations","archive_requests","opaque_body_reads","accepted_proof_replays","native_processes","ref_mutations"])ck("zero "+k,report[k]===0);
 ck("actual final ancestry disclosed",report.author_packet_final==="60d188ca2f98dd2bb92b45b5fa6e6a7b1589b213"&&report.publication_qualification.final_global_additions===13&&report.publication_qualification.candidate_receipt_additions===1&&report.publication_qualification.previously_sealed_receiver_control_graft_additions===12);
 return {schema:"p196-ten-four-three-upper-bound-independent-report-contract-v1",status:C.every(v=>v.pass)?"PASS":"FAIL",checks_passed:C.filter(v=>v.pass).length,checks_failed:C.filter(v=>!v.pass).length,checks:C};
}

module.exports={run,extract,declarations,checkReport};
