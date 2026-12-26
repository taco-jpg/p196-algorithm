function validate(input,H){
 const checks=[],check=(name,ok)=>checks.push({name,pass:!!ok});
 const {source,expected,decls,contracts,suppliers,bank,core,standard,layouts,newReads,oldPeers,openingPeer,earlierPeer}=input;
 const compact=s=>s.replace(/\s+/g,"");
 const splitTop=(s,d)=>{let depth=0,last=0,out=[];for(let i=0;i<s.length;i++){if("([{".includes(s[i]))depth++;else if(")]}".includes(s[i]))depth--;if(depth===0&&s.slice(i,i+d.length)===d){out.push(s.slice(last,i).trim());last=i+d.length;i+=d.length-1;}}out.push(s.slice(last).trim());return out;};
 const stripSafe=s=>{s=s.trim();while(s[0]==="("&&s.at(-1)===")"){let d=0,encl=true;for(let i=0;i<s.length-1;i++){if(s[i]==="(")d++;else if(s[i]===")")d--;if(d===0){encl=false;break;}}if(!encl)break;s=s.slice(1,-1).trim();}return s;};
 const project=(s,path)=>{s=stripSafe(s);for(const i of path){const p=splitTop(s,"∧");if(p.length<2)throw Error("Non-conjunction at "+s);s=stripSafe(i===1?p[0]:p.slice(1).join(" ∧ "));}return s;};
 const contract=n=>contracts.find(x=>x.name===n);
 const def=n=>contract(n).text.split(":=").slice(1).join(":=").trim();
 const headerReturn=t=>t.slice(t.lastIndexOf(" :\n")+4,-2).trim();
 check("source.sha256",H.sha256(source)===expected.sha256);
 check("source.bytes",H.utf8(source).length===expected.bytes);
 check("source.git_blob",H.gitBlobOfText(source,H.utf8)===expected.git_blob);
 check("source.imports",JSON.stringify([...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]))===JSON.stringify(expected.imports));
 check("source.five_public_bodies",decls.filter(x=>x.kind==="theorem"&&!x.private).length===5);
 check("source.no_private_bodies",decls.filter(x=>x.kind==="theorem"&&x.private).length===0);
 check("source.two_definitions",decls.filter(x=>x.kind==="definition").length===2);
 check("source.audit_names",JSON.stringify([...source.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]))===JSON.stringify(expected.audits));
 check("source.no_replacement_proof",!/\bsorry\b|\badmit\b|\bnative_decide\b|^axiom /m.test(source));
 check("source.no_private_alias",!source.includes("mkPrivateNameCore"));
 for(const d of decls){
  check("declaration."+d.name+".complete",source.includes(d.text));
  check("declaration."+d.name+".hash",H.sha256(d.text)===d.sha256);
  check("declaration."+d.name+".header",d.text.startsWith(d.header)&&d.header.endsWith(":=")&&H.sha256(d.header)===d.header_sha256);
  check("declaration."+d.name+".body",d.text.slice(d.text.indexOf(":=")+2).trim()===d.body&&H.sha256(d.body)===d.body_sha256);
 }
 const cm=new Map(core.pairs.map((p,i)=>[p.module,{tuple:p,ordinal:i+1}]));
 check("authority.count",core.accepted_count===620&&core.pairs.length===620);
 check("authority.subject_not_accepted",!cm.has(expected.module));
 check("suppliers.count",suppliers.length===15);
 check("suppliers.accepted_count",suppliers.filter(x=>x.accepted_tuple).length===9);
 check("suppliers.pending_count",suppliers.filter(x=>!x.accepted_tuple).length===6);
 for(const x of suppliers){
  const t=bank[x.module];check("supplier."+x.module+".sha",H.sha256(t)===x.sha256);
  check("supplier."+x.module+".bytes",H.utf8(t).length===x.bytes);
  check("supplier."+x.module+".git",H.gitBlobOfText(t,H.utf8)===x.git_blob);
  check("supplier."+x.module+".imports",JSON.stringify([...t.matchAll(/^import (.+)$/gm)].flatMap(y=>y[1].split(/\s+/)))===JSON.stringify(x.imports));
  if(x.accepted_tuple){const a=cm.get(x.module);
   check("supplier."+x.module+".tuple",a&&JSON.stringify(a.tuple)===JSON.stringify(x.accepted_tuple));
   check("supplier."+x.module+".ordinal",a&&a.ordinal===x.ordinal);
   check("supplier."+x.module+".source_core",a&&a.tuple.source_sha256===x.sha256);
  }else check("supplier."+x.module+".pending",!cm.has(x.module)&&x.ordinal===null);
 }
 check("contracts.count",contracts.length===27);
 for(const c of contracts){
  check("contract."+c.name+".literal",bank[c.module].includes(c.text));
  check("contract."+c.name+".hash",H.sha256(c.text)===c.sha256);
  check("contract."+c.name+".source_identity",H.sha256(bank[c.module])===c.source_sha256&&H.gitBlobOfText(bank[c.module],H.utf8)===c.source_git_blob);
  check("contract."+c.name+".complete_boundary",c.kind.includes("header")?c.text.endsWith(":="):(c.text.includes(":=")||/^\s*\|/m.test(c.text)));
 }
 check("standard.count",standard.contracts.length===6);
 check("standard.source_count",standard.full_standard_source_bindings.length===2);
 for(const c of standard.contracts){
  check("standard."+c.name+".hash",H.sha256(c.text)===c.sha256);
  check("standard."+c.name+".binding",standard.full_standard_source_bindings.some(b=>b.path===c.source_path&&b.sha256===c.source_sha256&&b.git_blob===c.source_git_blob));
 }
 const cont=splitTop(def("SevenContinuationTrace"),"∧");
 check("continuation.fields8",cont.length===8);
 check("continuation.obtains8",layouts.continuation.bound_identifiers.length===8);
 for(let i=0;i<cont.length;i++)check("continuation.field."+i,compact(cont[i])===compact(layouts.continuation.fields[i]));
 check("continuation.bound_names",compact(source.match(/obtain ⟨[\s\S]*?⟩ := hCont/)[0])===compact("obtain ⟨"+layouts.continuation.bound_identifiers.join(",")+"⟩ := hCont"));
 const sj=def("SevenSevenSameJTrace"),fields=splitTop(sj.slice(sj.indexOf(",")+1),"∧");
 check("same_j.six_witnesses",sj.startsWith("∃ (z : Nat) (R X J Y S : List Nat),")&&layouts.same_j.witnesses.length===6);
 check("same_j.fields28",fields.length===28&&layouts.same_j.fields.length===28);
 for(let i=0;i<fields.length;i++)check("same_j.field."+i,compact(fields[i])===compact(layouts.same_j.fields[i]));
 const sjo=source.match(/obtain ⟨z,R,X,J,Y,S,[\s\S]*?⟩ := hSame/)[0];
 check("same_j.bound_names",compact(sjo)===compact("obtain ⟨"+layouts.same_j.bound_identifiers.join(",")+"⟩ := hSame"));
 check("same_j.reverse0_field",compact(fields[18])===compact("exitCarry (z::R).reverse 0=0"));
 check("same_j.actual_r_head",compact(fields[0])===compact("Q 49=7::z::R"));
 check("same_j.actual_j_reverse1",compact(fields[16])===compact("exitCarry J.reverse 1=1"));
 check("word_transport.hz9",source.includes("simpa only [h49,List.tail_cons,List.headD_cons] using h9"));
 check("word_transport.reverse_quotient",source.includes("have hquot : (9+exitCarry R.reverse 0)/10=0 := by")&&source.includes("simpa only [hz9,List.reverse_cons,exit_append,exitCarry] using hzr"));
 check("word_transport.true_R_outlet",source.includes("have hRr : exitCarry R.reverse 0=0 := by omega"));
 check("word_transport.physical_same_R",source.includes("simpa only [h49,List.tail_cons] using hRr"));
 check("word_transport.physical_same_J",source.includes("simpa only [h51,List.tail_cons] using hJr"));
 check("generic.fortynine_first_word_field",compact(project(def("FortyNineFiftyTwoTrace"),[1]))===compact("FortyNineFiftyTwoWords (Q 49) (Q 50) (Q 51)"));
 for(const name of ["phase49_nine_same_j_complete","two_same_j_fiftyfive_sources","two_fiftyfive_sixty_sources"]){
  const hd=contract(name).text;
  check("generic."+name+".no_K2_hypothesis",!/\bhk2\b|\(Q 43\)|ReturningLeftCap/.test(hd));
  check("generic."+name+".one_Q",hd.includes("(Q : Nat → List Nat)"));
 }
 for(let i=0;i<layouts.exact_calls.length;i++)check("generic.call."+i,compact(source).includes(compact(layouts.exact_calls[i])));
 const w=decls.find(x=>x.name==="NineSixtyWords").body;
 check("output.words_exact3",compact(w)===compact("TwoSameJWords Q ∧ TwoFiftyFiveWords Q ∧ TwoSixtyWords Q"));
 check("output.raw_constructor",source.includes("exact ⟨hlate,h55.2,h60.2⟩"));
 const opening=def("SevenSevenOpeningFacts"),imp=project(opening,[2,2,2,2]),parts=splitTop(imp,"→");
 check("opening.exact_antecedent",compact(parts[0])===compact("(Q 45).tail.tail.headD 0=8"));
 check("opening.exact_conclusion",compact(project(parts.slice(1).join("→"),[2,2,2,2]))===compact("(Q 49).tail.headD 0=9"));
 check("opening.exact_double_projection",source.includes(layouts.projections.opening_h9));
 const late=headerReturn(contract("returning_phase56_sixty_head_rows").text);
 const lateExpected=["Head12CompleteTrace Q","FiftyHeadTrace Q","FiftyOneFiftyThreeTrace Q","FiftyFourFiftyFiveTrace Q","FiftySixSixtyTrace Q","FiftySixSixtyHeadRows Q"];
 check("late.generic_universal_header",contract("returning_phase56_sixty_head_rows").text.includes("(h : ReturningLeftCap 0 Q)")&&!contract("returning_phase56_sixty_head_rows").text.includes("hk2"));
 check("late.six_fields",splitTop(late,"∧").length===6);
 for(let i=0;i<6;i++)check("late.field."+i,compact(splitTop(late,"∧")[i])===compact(lateExpected[i]));
 check("late.phase54_projection",project(late,[2,2,2,1])==="FiftyFourFiftyFiveTrace Q");
 check("late.head_rows_projection",project(late,[2,2,2,2,2])==="FiftySixSixtyHeadRows Q");
 const c4=bank[contract("returning_phase56_sixty_head_rows").module],coupled=bank[contract("Head12CompleteTrace").module];
 check("namespace.head12_defining_scope",coupled.includes("namespace PhaseThirtyThreeTwelveCoupledTrace"));
 check("namespace.head12_current_qualification",source.includes("PhaseThirtyThreeTwelveCoupledTrace.Head12CompleteTrace Q"));
 check("namespace.late_supplier_open",c4.includes("open PhaseThirtyThreeTwelveCoupledTrace")&&c4.includes("PhaseFiftyHeadExclusion"));
 const nc=decls.find(x=>x.name==="NineSixtyContinuation").body;
 check("continuation.output_four_fields",splitTop(nc,"∧").length===4);
 check("continuation.preserves_whole_late",compact(project(nc,[1]))===compact(layouts.late_fields.join(" ∧ ")));
 check("continuation.preserves_opening",project(nc,[2,1])==="SevenSevenOpeningFacts Q");
 check("continuation.two_conditional_outputs",compact(project(nc,[2,2,1]))===compact("(Q 49).tail.headD 0=9 → NineSixtyWords Q")&&compact(project(nc,[2,2,2]))===compact("(Q 45).tail.tail.headD 0=8 → NineSixtyWords Q"));
 for(const [parentName,newName,path] of [
 ["returning_phase43_seven_seven_same_j","returning_phase43_seven_seven_nine_sixty",[1,1,1,1]],
 ["returning_phase12_two_second9_seven_seven_same_j","returning_phase12_two_second9_seven_seven_nine_sixty",[1,1,1,2,1]]
 ]){
  const parent=headerReturn(contract(parentName).text),next=headerReturn(decls.find(x=>x.name===newName).header);
  check("physical."+newName+".complete_parent_preserved",compact(project(next,[1]))===compact(parent));
  check("physical."+newName+".continuation_projection",project(parent,path)==="SevenContinuationTrace Q");
  check("physical."+newName+".earlier_projection",project(parent,[1,2])==="SevenSevenEarlierTrace Q");
  check("physical."+newName+".same_j_projection",project(parent,[2])==="SevenSevenSameJTrace Q");
  check("physical."+newName+".actual_old_call",source.includes("have hkeep := "+parentName+" Q h"));
  check("physical."+newName+".new_conjunct",project(next,[2])==="NineSixtyContinuation Q");
 }
 for(const r of newReads){
  check("retained_read."+r.path+".sha",H.sha256(r.text)===r.sha256);
  check("retained_read."+r.path+".bytes",H.utf8(r.text).length===r.bytes);
  check("retained_read."+r.path+".git",H.gitBlobOfText(r.text,H.utf8)===r.git_blob_computed);
 }
 for(const p of oldPeers){
  check("adopted_peer."+p.target.position+".sha",H.sha256(p.text)===p.target.source_review.sha256);
  check("adopted_peer."+p.target.position+".bytes",H.utf8(p.text).length===p.target.source_review.bytes);
  check("adopted_peer."+p.target.position+".git",H.gitBlobOfText(p.text,H.utf8)===p.target.source_review.git_blob);
  check("adopted_peer."+p.target.position+".source",H.sha256(bank[p.target.module])===p.target.source_sha256);
 }
 check("adopted_opening_peer.sha",H.sha256(openingPeer)==="487dd00bc75557b0ee3b5d8cf66c79d1049621132c911fc1b2b80a1710f63844");
 check("adopted_earlier_peer.sha",H.sha256(earlierPeer)==="cc1a15d07f3df2c9e5e6c8ab6e1631c3ff1a87f31b86774b3ab418d057dc4abb");
 return {schema:"p196-seven-seven-nine-sixty-independent-validation/v1",method:"Full-source identities, complete consumed contracts, actual-word layouts, exact projections and retained-prefix checks supporting manual full-body review. No scalar enumeration, proof query or Lean execution.",check_count:checks.length,pass_count:checks.filter(x=>x.pass).length,all_pass:checks.every(x=>x.pass),failures:checks.filter(x=>!x.pass),checks};
}
