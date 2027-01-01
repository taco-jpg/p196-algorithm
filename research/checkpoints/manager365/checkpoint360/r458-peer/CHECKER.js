return function(B,M){
"use strict";
const S=p=>{if(typeof B[p]!=="string")throw Error("Missing exact body "+p);return B[p];},J=p=>JSON.parse(S(p));
const H=Function(S("58836c0d968a29d2422532fc3d87d75da94588c2"))(),Z=J("1ec2fae739b73decb109f9881a90dce657ecb645");
const R=Function(Z.R+";return {maskLeanPreservingLength};")(),E=Function(Z.R+"\n"+Z.E+"\nscanLean=maskLeanPreservingLength;return {apiDecl,binderArgs};")(),P=Function(S("ee957a31dab15c6531688033c4309525b19ccf26"))();
const checks=[],short=x=>{const s=JSON.stringify(x);return s&&s.length>400?{serialized_identity:H.ident(s)}:x;};
const eq=(id,a,b)=>{const pass=JSON.stringify(a)===JSON.stringify(b);checks.push({id,pass,...(pass?{}:{actual:short(a),expected:short(b)})});},ok=(id,p)=>checks.push({id,pass:!!p});
const norm=s=>R.maskLeanPreservingLength(s).replace(/\s+/g," ").trim(),clean=s=>s===null?null:s.slice(0,R.maskLeanPreservingLength(s).trimEnd().length).trimEnd();
function outer(s){s=norm(s);while(s.startsWith("(")&&s.endsWith(")")){let depth=0,whole=true;for(let n=0;n<s.length;n++){if(s[n]==="(")depth++;if(s[n]===")")depth--;if(!depth&&n<s.length-1){whole=false;break;}}if(!whole)break;s=s.slice(1,-1).trim();}return s;}
function ordered(id,s,tokens){let last=-1;tokens.forEach((t,n)=>{const at=s.indexOf(t,last+1);ok(id+"."+n,at>last);last=at;});}
const contains=(id,s,t)=>ok(id,norm(s).includes(norm(t)));
for(const rec of M.inputs)eq("input."+rec.identity.git_blob,H.ident(S(rec.identity.git_blob)),rec.identity);
eq("input.unique",new Set(M.inputs.map(r=>r.identity.git_blob)).size,M.inputs.length);
const source=S(M.selection.source),api=J(M.selection.api),parent=J(M.selection.parent_api),all=[...api.declarations,...api.used_contracts],own=Object.fromEntries(api.declarations.map(d=>[d.name,d]));
const owners=[...new Set(all.map(d=>d.owner))],find=n=>{const ds=all.filter(d=>d.name===n);if(ds.length!==1)throw Error("Contract count "+n+": "+ds.length);return ds[0];};
eq("api.inventory",[api.declarations.length,api.used_contracts.length,all.length,owners.length],[6,271,277,61]);
eq("api.unique",new Set(all.map(d=>d.owner+"|"+d.qualified)).size,277);
eq("api.parent_literal",api.used_contracts.slice(0,266),[...parent.used_contracts,...parent.declarations]);
eq("api.added_imports",api.used_contracts.slice(266).map(d=>d.name),["OneTenReturnAt","OneTenTwoStepData","OneTenCanonicalWalk","OneTenExitData","one_ten_to_existing_exit"]);
for(const owner of owners)eq("mask.length."+owner,R.maskLeanPreservingLength(S(owner)).length,S(owner).length);
for(let n=0;n<all.length;n++){
 const d=all[n],x=E.apiDecl(S(d.owner),d.name,d.owner,d.kind);
 for(const f of ["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration","owner","offset","opens"])eq("contract."+n+"."+f,["body","declaration"].includes(f)?clean(x[f]):x[f],["body","declaration"].includes(f)?clean(d[f]):d[f]);
 eq("contract."+n+".literal",S(d.owner).slice(d.offset,d.offset+d.declaration.length),d.declaration);
}
eq("source.imports",source.match(/^import [^\n]+/gm),["import P196.Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightBand","import P196.Direct196Nongrowth.TwoEntryTenOneVariableTransport"]);
eq("source.options",source.match(/^set_option [^\n]+/gm),["set_option autoImplicit false","set_option Elab.async false"]);
eq("source.declarations",[...R.maskLeanPreservingLength(source).matchAll(/^(?:private )?(?:def|theorem) (\w+)/gm)].map(m=>m[1]),api.declarations.map(d=>d.name));
eq("source.arities",api.declarations.map(d=>d.arity),[11,12,19,26,16,17]);
eq("source.private_copies",api.copied_private,[]);
ok("source.no_escape",!/\b(?:sorry|admit|axiom|by_contra|native_decide|unsafe|Mathlib|implemented_by|fin_cases|interval_cases)\b|\bNat\.find\b/.test(R.maskLeanPreservingLength(source)));
ok("source.no_old_phase_cast",!/\b(?:EarlierQOneActualPorts|TenCarryPhaseAt|TenCanonicalWalk)\b/.test(R.maskLeanPreservingLength(source)));
eq("api.source_identity",api.source,H.ident(source));eq("api.public_identity",api.public,H.ident(S(M.selection.public)));eq("api.full_identity",api.full,H.ident(S(M.selection.full)));
const pub=P.blocks(S(M.selection.public)),full=P.blocks(S(M.selection.full)),parentBlocks=P.blocks(S(M.selection.parent_full)),donor=P.blocks(S("46500dd76af245501f65f299e8779409e0885f42"));
function counts(bs){const ps=bs.map(b=>norm(b.proof)),t=ps.filter(x=>x==="exact rfl"||x==="exact Iff.rfl").length,r=ps.filter(x=>x.startsWith("funext")&&/\bcases\b[\s\S]*rfl/.test(x)).length,c=ps.filter(x=>x.startsWith("constructor ")).length;return[bs.length,bs.reduce((n,b)=>n+b.args.length,0),t+r+c,t,r,c];}
eq("audit.public_counts",counts(pub),[6,101,3,3,0,0]);eq("audit.full_counts",counts(full),[581,6342,337,331,5,1]);eq("audit.parent_counts",counts(parentBlocks),[572,6195,332,326,5,1]);
eq("audit.query_order",full.map(b=>b.query),[...S(M.selection.full).matchAll(/^#print axioms (\S+)/gm)].map(m=>m[1]));eq("audit.unique_queries",new Set(full.map(b=>b.query)).size,581);
const addedNames=["OneTenCanonicalWalk","OneTenExitData","one_ten_to_existing_exit"],added=addedNames.map(n=>{const f=donor.filter(b=>b.query===find(n).qualified);if(f.length!==1)throw Error("Donor assertion "+n);return f[0];});
eq("audit.full_sequence",full.map(b=>b.query),[...parentBlocks,...added,...pub].map(b=>b.query));
parentBlocks.forEach((b,n)=>eq("audit.parent_literal."+n,full[n].block,b.block));added.forEach((b,n)=>eq("audit.donor_literal."+n,full[572+n].block,b.block));pub.forEach((b,n)=>eq("audit.public_literal."+n,full[575+n].block,b.block));
for(const n of ["OneTenReturnAt","OneTenTwoStepData"]){const q=find(n).qualified;eq("audit.shared."+n,parentBlocks.find(b=>b.query===q).block,donor.find(b=>b.query===q).block);}
function audit(d,b,label){
 ok(label+".present",!!b);if(!b)return;
 eq(label+".args",b.args,d.args);eq(label+".binders",norm(b.binders),norm(d.binders));ok(label+".namespace",b.opens.includes(d.namespace));
 if(d.qualified==="DecimalDigits.carry"){eq(label+".body",norm(b.type),"DecimalDigits.carry q = (fun n => match n with | 0 => 0 | i + 1 => (q i + DecimalDigits.carry q i) / 10)");eq(label+".proof",norm(b.proof),"funext n cases n <;> rfl");}
 else if(d.kind==="theorem"){eq(label+".type",outer(b.type),outer(d.type));eq(label+".application",norm(b.proof).replace(/^exact @/,"exact "),norm("exact "+d.qualified+" "+d.args.join(" ")));}
 else {const op=d.type==="Prop"?"↔":"=",at=b.type.indexOf(op);ok(label+".operator",at>=0);eq(label+".lhs",norm(b.type.slice(0,at)),norm(d.qualified+" "+d.args.join(" ")));eq(label+".body",outer(b.type.slice(at+op.length)),outer(d.body));eq(label+".proof",norm(b.proof),d.type==="Prop"?"exact Iff.rfl":"exact rfl");}
}
const fullMap=new Map(full.map(b=>[b.query,b]));api.declarations.forEach((d,n)=>{audit(d,pub[n],"audit.public."+n);audit(d,fullMap.get(d.qualified),"audit.own_full."+n);});api.used_contracts.forEach((d,n)=>{if(!d.header.startsWith("private "))audit(d,fullMap.get(d.qualified),"audit.imported."+n);});
ok("audit.carry_owner",!/\bFoldedDecimal\.carry\b/.test(S(M.selection.full)));
const authorManifest=J("4ac353e2ee386101e59165daecdc5c3fe924a5d4"),I=Object.fromEntries(authorManifest.inputs.map(x=>[x.role,S(x.identity.git_blob)]));
const generated=Function(S("805b34f2a02d7ffb5806b3b0c80eae5ad5887239"))()(I);eq("generator.public",generated.public,S(M.selection.public));eq("generator.full",generated.full,S(M.selection.full));
const inv=J("f060165f8fb1dc2b72e9d1beaeb46822a323073b");
eq("inverse.source.base",inv.source.base,"");eq("inverse.source.ops",inv.source.operations.map(x=>x.op),["append_exact"]);eq("inverse.source.forward",inv.source.base+inv.source.operations[0].text,source);eq("inverse.source.after_identity",H.ident(source),inv.source.after);eq("inverse.source.reverse",source.slice(0,-inv.source.operations[0].text.length),inv.source.base);
eq("inverse.public.identity",H.ident(S(M.selection.public)),inv.public.after);eq("inverse.generator.identity",H.ident(S("805b34f2a02d7ffb5806b3b0c80eae5ad5887239")),inv.public.generator);
const [imp,suffix1,suffix2]=inv.full.operations,oldAudit=S(inv.full.before.git_blob),newAudit=S(inv.full.after.git_blob);eq("inverse.full.operations",inv.full.operations.map(x=>x.op),["replace_first_import","append_exact","append_exact"]);eq("inverse.full.import_before",oldAudit.split("\n")[0],imp.before);eq("inverse.full.forward",imp.after+oldAudit.slice(imp.before.length)+suffix1.text+suffix2.text,newAudit);eq("inverse.full.tail",newAudit.slice(-suffix1.text.length-suffix2.text.length),suffix1.text+suffix2.text);eq("inverse.full.reverse",imp.before+newAudit.slice(imp.after.length,-suffix1.text.length-suffix2.text.length),oldAudit);
eq("inverse.api.before",H.ident(S(inv.api.before.git_blob)),inv.api.before);eq("inverse.api.after",H.ident(S(inv.api.after.git_blob)),inv.api.after);eq("inverse.api.parent_counts",[inv.api.parent_used_count,inv.api.parent_own_count],[254,12]);eq("inverse.api.added",inv.api.additional_imported,api.used_contracts.slice(266));eq("inverse.api.own",inv.api.own,api.declarations);
const forwarded={...parent,...inv.api.selected_metadata,declarations:inv.api.own,used_contracts:[...parent.used_contracts,...parent.declarations,...inv.api.additional_imported]};
const restored=Object.fromEntries(inv.api.parent_key_order.map(k=>[k,k==="declarations"?api.used_contracts.slice(254,266):k==="used_contracts"?api.used_contracts.slice(0,254):inv.api.original_metadata[k]]));
eq("inverse.api.forward",JSON.stringify(forwarded,null,2)+"\n",S(M.selection.api));eq("inverse.api.reverse",JSON.stringify(restored,null,2)+"\n",S(M.selection.parent_api));
const ep=own.seventeen_high_eighteen_prior_eight_one,epOld=parent.declarations.find(d=>d.name==="seventeen_high_eighteen_prior_eight_band"),data=own.SeventeenHighEighteenPriorEightOneData,record=own.EighteenPriorEightOneTransportAt,selected=own.PriorEightOneTenSelectedAt,selectProof=own.select_existing_one_ten_first_departure,local=own.actual_prior_eight_one_transport;
eq("endpoint.binders",ep.binders,epOld.binders);eq("endpoint.args",ep.args,epOld.args);eq("endpoint.arity",ep.arity,17);
eq("endpoint.parent_first",ep.type,"("+epOld.type+") ∧\n    SeventeenHighEighteenPriorEightOneData L W P J a r u v q h p g b c e f");
eq("endpoint.parent_call_once",(ep.body.match(/have retained := seventeen_high_eighteen_prior_eight_band/g)||[]).length,1);
ordered("endpoint.scope_order",ep.body,["refine ⟨retained, ?_⟩","intro k hk exited before i data","intro count positive bounded walk eighteen","supplied.2 count positive bounded walk eighteen","intro regularNine uOutZero vOutOne nextVFourteen kappa","precursorSupply regularNine uOutZero vOutOne nextVFourteen kappa","intro bHigh aFirst bFirst aLast cLow","priorSupply bHigh aFirst bFirst aLast cLow","intro eightValue","have earlier := prior.2 eightValue","refine ⟨earlier, ?_⟩","intro qTen hNine","before (n - 3)","exact actual_prior_eight_one_transport"]);
contains("endpoint.same_before",ep.body,"have index : 3 + (n - 3) = n := by omega");contains("endpoint.actual_same_entry",ep.body,"earlier (by omega) sameExit exited fullBefore qTen hNine");
const supply=J("818219f7913497c9d01a021b69cf22a5710a046a");eq("supply.binders",supply.original17.binders,ep.binders);eq("supply.args",supply.original17.arguments,ep.args);eq("supply.parent",supply.original17.whole_parent_type,epOld.type);eq("supply.zero_added",supply.original17.new_arguments,0);eq("supply.selected_parent",supply.original17.selected_parent_owner,M.selection.parent_source);
eq("supply.quantified",supply.quantified_endpoint.complete_body,data.body);eq("supply.local_header",supply.local_inputs.complete_header,local.header);eq("supply.selected_record",supply.selected_record.complete_body,selected.body);eq("supply.source_exit",supply.selected_record.source_exit_contract,find("OneTenExitData").declaration);eq("supply.endpoint",supply.endpoint.complete_body,record.body);
eq("supply.terminal_five",supply.guards.terminal_five,["q (s + 1) = 9","carry u (s + 1) = 0","carry v (s + 1) = 1","v (s + 1) = 14","carry r (s + 1) = 1"]);eq("supply.outer_five",supply.guards.outer_five,["carry b s = 1","carry a (s + 1) = 1","carry b (s + 1) = 1","carry a (s + 2) = 0","carry c (s - 1) = 0"]);eq("supply.earlierQ8",supply.guards.earlier_q8,"q (s - 5) = 8");eq("supply.new_conditionals",supply.guards.new_conditional_only,["q (s - 6) = 10","h (s - 6) = 9"]);
ordered("selector.same_witness",selectProof.body,["have saved := old","rcases old with","selected, positive, bounded, notLastTen, walk, lastStep, outcome","have selectedRecord","have one : selected = 1","by_cases same : selected = 1","(walk 0 (by omega)).2 (by omega)","have returned : OneTenReturnAt","rcases returned","exact ⟨saved, selected, selectedRecord, one⟩"]);
eq("selector.both_return_branches",(selectProof.body.match(/False.elim \(notTen qTen\)/g)||[]).length,2);contains("selector.phase_twelfth_field",selectProof.body,"⟨_a, _m, _n, _flat, _growing, _ul, _vl, _ub, _vb, _u, _v, qTen, _rest⟩");
eq("selector.phase_q_field",norm(find("OneTenPhaseAt").body.split("∧")[11]),"q i = 10");contains("selector.walk_link",find("OneTenCanonicalWalk").body,"(t + 1 < count → OneTenReturnAt");
ordered("local.room_before_call",local.body,["have state : OneTenPhaseAt","have width := outer.2.2.2.1.1","have followingRoom := outer.2.2.2.2.1","have precursor := outer.2.1.1","rcases system","have room : j < W","have later : s - 6 < j","have sameBefore","have kept := one_ten_to_existing_exit","have notTen","have selected := select_existing_one_ten_first_departure"]);
contains("local.H4_projection",local.body,"have fourValue := four.1.2.2.1");eq("local.H4_third_field",norm(find("H4NineAt").body.split("∧")[2]),"h i = hValue");
contains("local.Outer_fourth",find("EighteenPriorEightOuterAt").body,"EighteenJointOuterData L J a b c e f s ∧ EightSevenOuterIncoming L J c e f ∧ s + 1 < J");
eq("local.incoming_width",norm(find("EightSevenOuterIncoming").body.split("∧")[0]),"J + 1 = L");
contains("local.System_maps",find("EightEntrySystem").body,"(∀ i, i < W → nextColumns u W i = v i) ∧ (∀ i, i < W → nextColumns v W i = q i)");
contains("local.flat_state",local.body,"exact supplied qTen");contains("local.before",local.body,"exact before t (by omega) upper");
const cons=J("1f8c6f94bf911b4912bacd62a300c33372eb3286");eq("consumer.calls",cons.calls,1);eq("consumer.actual_call_count",(R.maskLeanPreservingLength(source).match(/\bone_ten_to_existing_exit\b/g)||[]).length,1);contains("consumer.exact_call",local.body,cons.exact_call);
for(const [group,ds] of [["transport",cons.transport],["phase",cons.phase],["parent_suppliers",cons.parent_suppliers]])ds.forEach((d,n)=>eq("consumer."+group+"."+n,d,find(d.name)));
eq("consumer.transport_owner",H.ident(S("d0c51bdebc5af48830787af96d79e62e78e24c91")),cons.transport_owner);eq("consumer.phase_owner",H.ident(S("4a2a407847bfdb0de85cc6893f5e07ea151e830e")),cons.phase_owner);
contains("local.notTen_same_q",local.body,"rw [twoIndex, qEntry]");contains("local.extract_selected",local.body,"obtain ⟨count, actualSelection, one⟩ := selected.2");contains("local.preserve_selected",local.body,"have savedSelection := actualSelection");
ordered("local.selected_outcome",local.body,["have strict","have actualBand","rcases outcome with terminal | growing","· omega","· exact growing.2.1"]);
contains("local.middle_projection",local.body,"kept.1.2.2.2.2.2.1");eq("local.TwoStep_sixth",norm(find("OneTenTwoStepData").body.split("∧")[5]),"OneTenMiddleAt W P q h p g u v (i + 1) a m n");
for(const [n,t] of ["s - 6 + 2 = s - 4","s - 6 + 2 * count = s - 4","(s - 6 + 2 * count) + 1 = s - 3","s - 2 = i","s - 3 = i - 1"].entries())contains("local.index."+n,local.body,t);
for(const [n,t] of ["s - 6 = i - 4","s - 6 + 1 = i - 3","s - 6 + 2 * selected = i - 2","(s - 6 + 2 * selected) + 2 = i","s - 6 + 2 * selected < i","j = i + 3","q (i - 1) = 17"].entries())contains("record.index."+n,record.body,t);
for(const [n,t] of ["qEntry","rEntry","uEntry","vEntry","rIn","rBack","uIn","vIn","uBack","vBack","qLow","qBack"].entries())ok("local.actual_port."+n,new RegExp("using "+t+"\\b").test(local.body));
for(const [n,t] of ["q (s - 4) = 1","r (s - 4) = 9","u (s - 4) = 9","v (s - 4) = 0","q (s - 3) = 17"].entries())contains("precursor.port."+n,find("HighEighteenEntryPrecursorAt").body,t);
contains("record.whole_old_first",record.body,"EighteenPriorEightEarlierAt L W P J a r u v q h p g b c e f i s j ∧");
contains("record.whole_selected",record.body,"∃ selected, PriorEightOneTenSelectedAt W P q h p g u v (s - 6) j selected ∧ selected = 1");
contains("record.complete_laststep",selected.body,"OneTenTwoStepData W P q h p g u v (i + 2 * (selected - 1)) j (carry u (i + 2 * (selected - 1))) (carry u (W - (i + 2 * (selected - 1)))) (carry v (W - (i + 2 * (selected - 1))))");
contains("record.terminal_retained",selected.body,"i + 2 * selected = j ∧ GrowingCoupledLowExit");contains("record.interior_retained",selected.body,"i + 2 * selected < j ∧ GrowingCoupledNineAt");
for(const [n,pin] of ["5f27fa339d73828775bf0efe61c21cde0fa538c2","d0c51bdebc5af48830787af96d79e62e78e24c91"].entries()){const ns=S(pin).match(/^namespace (Direct196Nongrowth\.\S+)/m)[1];ok("import.direct."+n,source.includes("import P196."+ns+"\n"));}
ok("import.phase_via_transport",S("d0c51bdebc5af48830787af96d79e62e78e24c91").includes("import P196.Direct196Nongrowth.TwoEntryTenOneTwoStepReturn"));
const author=J("eeb1b30384fae4ef7da20aa2cd104dc70ef69071"),repro=J("1e6c9fc6f454e8626a01fa0f371c3add05595d1a");eq("author.counts",[author.counts.checks,author.counts.passed,author.counts.failed],[6462,6462,0]);eq("author.reproduction",repro.observed_report,H.ident(S("eeb1b30384fae4ef7da20aa2cd104dc70ef69071")));eq("author.byte_exact",repro.byte_exact,true);
for(const [label,pin,num] of [["author","5062811828e8a26167529153d4f24b03c288195f",18],["parent_peer","00f0c5ab6a50374698ae20ab79c3c371242e5050",16],["transport_peer","7199791e1b9292c9929e310d35361077b77b34b5",8]]){const c=J(pin);eq("custody."+label+".member_count",c.members.length,num);c.members.forEach((m,n)=>eq("custody."+label+"."+n,H.ident(m.body),m.identity));}
const dep=J("4528b104a0fca4442eedc801823be51f55821293"),join=J("3430c5db78d6d40d5daeb3c23a5518a42b708c1b");eq("dependency.pending_preserved",dep.selected_parent.independent_peer,"R457_REVIEW_ACTIVE_AT_CONSTRUCTION");eq("dependency.selected_source",dep.selected_parent.source,H.ident(S(M.selection.parent_source)));eq("dependency.selected_api",dep.selected_parent.api,H.ident(S(M.selection.parent_api)));
for(const [name,pin] of [["decision","7b3227cdb543e8e3b5bf4c027c7012dc4f4475ec"],["complete","00f0c5ab6a50374698ae20ab79c3c371242e5050"],["receipt","67ba717cbf6a450c09cb20a242f031a71ceb8cf0"]])eq("dependency.additive."+name,join.parent_peer[name],H.ident(S(pin)));
for(const f of ["source","api","public","full"])eq("dependency.additive_unchanged."+f,join.r458_unchanged[f],H.ident(S(M.selection[f])));
const boundary=J("0283116c58ca296e380a4e13c148dbd74de3dba8");eq("boundary.next_q",boundary.retained.next_q,17);eq("boundary.source",boundary.source,H.ident(source));ok("boundary.explicit_unavailable",boundary.obstruction.includes("q(w+1)=8"));
const math=J("00f45f9085ece4bd43c4e25be2a4e712908218b7");eq("math.source",math.source,H.ident(source));eq("math.topics",math.topics.length,36);ok("math.no_defect",math.topics.every(t=>t.result==="NO_CONCRETE_DEFECT_FOUND"));
eq("execution",M.execution,{native:0,host:0,provider:0,ref:0,enumeration:0});
const failures=checks.filter(c=>!c.pass);
return {schema:"R458_INDEPENDENT_SOURCE_API_CHECK_REPORT_V1",status:failures.length?"CHANGES_REQUESTED_SOURCE_DATA":"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED",selection:Object.fromEntries(Object.entries(M.selection).map(([k,v])=>[k,H.ident(S(v))])),counts:{checks:checks.length,passed:checks.length-failures.length,failed:failures.length,inputs:M.inputs.length,contracts:277,source_owners:61,public:[6,101,3],full:[581,6342,337],body_partition:[331,5,1],mathematical_topics:36},checks,failures,scope:"Whole source/contract/audit/custody comparisons with length-preserving mask; mathematical inspection is separately recorded. No Lean/native acceptance or whole-cone-clean claim.",execution:M.execution};
};
