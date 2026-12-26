function validate(input,H){
 const checks=[],check=(name,ok)=>checks.push({name,pass:!!ok});
 const {source,expected,decls,contracts,suppliers,bank,core,standard,layouts,projection,peers,openingPeer}=input;
 const compact=s=>s.replace(/\s+/g,"");
 const splitTop=(s,d)=>{let depth=0,last=0,out=[];for(let i=0;i<s.length;i++){if("([{".includes(s[i]))depth++;else if(")]}".includes(s[i]))depth--;if(depth===0&&s.slice(i,i+d.length)===d){out.push(s.slice(last,i).trim());last=i+d.length;i+=d.length-1;}}out.push(s.slice(last).trim());return out;};
 const stripSafe=s=>{s=s.trim();while(s[0]==="("&&s.at(-1)===")"){let d=0,encl=true;for(let i=0;i<s.length-1;i++){if(s[i]==="(")d++;else if(s[i]===")")d--;if(d===0){encl=false;break;}}if(!encl)break;s=s.slice(1,-1).trim();}return s;};
 const project=(s,path,unfold={})=>{s=stripSafe(s);for(const i of path){if(unfold[s])s=stripSafe(unfold[s]);const p=splitTop(s,"∧");if(p.length<2)throw Error("Non-conjunction at "+s);s=stripSafe(i===1?p[0]:p.slice(1).join(" ∧ "));}return s;};
 const headerReturn=name=>{const t=contracts.find(x=>x.name===name).text;return t.slice(t.lastIndexOf(" :\n")+4,-2).trim();};
 check("source.sha256",H.sha256(source)===expected.sha256);
 check("source.bytes",H.utf8(source).length===expected.bytes);
 check("source.git_blob",H.gitBlobOfText(source,H.utf8)===expected.git_blob);
 check("source.imports",JSON.stringify([...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]))===JSON.stringify(expected.imports));
 check("source.body_count",decls.filter(x=>x.kind==="theorem").length===5);
 check("source.private_count",decls.filter(x=>x.kind==="theorem"&&x.private).length===1);
 check("source.public_count",decls.filter(x=>x.kind==="theorem"&&!x.private).length===4);
 check("source.definition_count",decls.filter(x=>x.kind==="definition").length===2);
 check("source.audit_names",JSON.stringify([...source.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]))===JSON.stringify(expected.audits));
 check("source.no_proof_substitution",!/\bsorry\b|\badmit\b|\bnative_decide\b|^axiom /m.test(source));
 for(const d of decls){
  check("declaration."+d.name+".complete",source.includes(d.text));
  check("declaration."+d.name+".hash",H.sha256(d.text)===d.sha256);
  check("declaration."+d.name+".header",d.text.startsWith(d.header)&&d.header.endsWith(":="));
  check("declaration."+d.name+".body",d.text.slice(d.text.indexOf(":=")+2).trim()===d.body);
 }
 const cm=new Map(core.pairs.map((p,i)=>[p.module,{tuple:p,ordinal:i+1}]));
 check("authority.count",core.accepted_count===620&&core.pairs.length===620);
 check("authority.subject_not_accepted",!cm.has(expected.module));
 check("suppliers.count",suppliers.length===13);
 check("suppliers.accepted_count",suppliers.filter(x=>x.accepted_tuple).length===9);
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
 check("contracts.count",contracts.length===23);
 for(const c of contracts){
  check("contract."+c.name+".literal",bank[c.module].includes(c.text));
  check("contract."+c.name+".hash",H.sha256(c.text)===c.sha256);
  check("contract."+c.name+".source_identity",H.sha256(bank[c.module])===c.source_sha256&&H.gitBlobOfText(bank[c.module],H.utf8)===c.source_git_blob);
  check("contract."+c.name+".complete_boundary",c.kind.includes("header")?c.text.endsWith(":="):(c.text.includes(":=")||/^\s*\|/m.test(c.text)));
 }
 check("standard.count",standard.contracts.length===25);
 check("standard.source_count",standard.full_standard_source_bindings.length===7);
 for(const c of standard.contracts){
  check("standard."+c.name+".hash",H.sha256(c.text)===c.sha256);
  check("standard."+c.name+".binding",standard.full_standard_source_bindings.some(b=>b.path===c.source_path&&b.sha256===c.source_sha256&&b.git_blob===c.source_git_blob));
 }
 for(const n of standard.numeral_procedures){
  check("standard."+n.name+".source_use",bank[n.accepted_supplier_module].includes(n.exact_existing_use));
  check("standard."+n.name+".current_use",source.includes(n.name));
 }
 check("standard.generated_cons_declaration",standard.generated_cons_injectivity.source_declaration_sha256===H.sha256(standard.generated_cons_injectivity.source_declaration));
 const rows=decls.find(x=>x.name==="SevenSevenPhase42Rows").body;
 const expectedRows=["(l=9 ∧ c=6 ∧ t=0 ∧ n=12 ∧ r=1)","(l=10 ∧ c=6 ∧ t=1 ∧ n=13 ∧ r=1)","(l=11 ∧ c=7 ∧ t=0 ∧ n=14 ∧ r=1)","(l=14 ∧ c=4 ∧ t=0 ∧ n=8 ∧ r=0)","(l=14 ∧ c=8 ∧ t=1 ∧ n=17 ∧ r=1)","(l=15 ∧ c=9 ∧ t=0 ∧ n=18 ∧ r=1)"];
 check("rows.exact",compact(rows)===compact(expectedRows.join(" ∨ ")));
 check("raw_record.witnesses",layouts.raw_record.witnesses.length===6);
 check("raw_record.fields",layouts.raw_record.proposition_fields.length===17);
 for(let i=0;i<input.expectedRawFields.length;i++)check("raw_record.field."+i,compact(layouts.raw_record.proposition_fields[i])===compact(input.expectedRawFields[i]));
 const ctor=decls.find(x=>x.name==="phase42_head7_complete").body.match(/exact ⟨c,D,n,A,l,R,[\s\S]*?⟩\s*$/)[0];
 check("raw_record.full_constructor",compact(ctor)===compact("exact ⟨"+layouts.raw_record.constructor.join(",")+"⟩"));
 for(const key of ["lower","phase40"]){
  const x=layouts[key],names=input.expectedLayouts[key];
  check("layout."+key+".size",x.bound_identifiers.length===names.length);
  check("layout."+key+".all_names",JSON.stringify(x.bound_identifiers)===JSON.stringify(names));
  for(let i=0;i<x.fields.length;i++)check("layout."+key+".field."+i,compact(x.fields[i])===compact(input.expectedLayoutFields[key][i]));
 }
 const scalarCall=source.match(/have hrows := phase42_head7_scalar[\s\S]*?(?=\n      exact)/)[0];
 const scalarExpected="have hrows := phase42_head7_scalar l c (exitCarry D.reverse 1) n (exitCarry A.reverse 0) (exitCarry N.reverse 0) "+layouts.scalar_call.premises.join(" ");
 check("scalar.exact_call",compact(scalarCall)===compact(scalarExpected));
 check("scalar.premise_count",layouts.scalar_call.premises.length===8);
 check("same_c.actual_equality",source.includes("have hCsame : C40=C := hC40actual.trans hCactual.symm"));
 check("same_c.bounds_transport",source.includes("simpa only [hCsame] using hC40")&&source.includes("simpa only [hCsame] using hC4"));
 check("same_c.final_actual_words",source.includes("simpa only [h41,h42,h43,List.tail_cons] using hnew"));
 const h40=contracts.find(x=>x.name==="returning_phase43_seven_phase40_sources").text;
 check("phase40.generic_header_no_head5",!h40.includes("(h5")&&!h40.includes("Q 49"));
 check("phase40.complete_trace_return",h40.includes("(SevenContinuationTrace Q ∧ SevenPhase42LowerTrace Q) ∧ SevenPhase40Trace Q"));
 const ordinary=headerReturn("returning_phase43_seven_seven_opening");
 const original=headerReturn("returning_phase12_two_second9_seven_seven_opening");
 check("projection.ordinary_lower",compact(project(ordinary,[1,1,1,2,1]))===compact("PhaseFortyThreeSevenPhaseFortyTwoLower.SevenPhase42LowerTrace Q"));
 check("projection.original_lower",compact(project(original,[1,1,1,2,2,1]))===compact("PhaseFortyThreeSevenPhaseFortyTwoLower.SevenPhase42LowerTrace Q"));
 check("projection.original_second",compact(project(original,[1,1,1,1]))===compact("PhaseTwelveTwoSecondNineContinuation.SecondNineContinuationTrace Q"));
 const second=contracts.find(x=>x.name==="SecondNineContinuationTrace").text.split(":=")[1].trim();
 check("projection.hp",compact(project(second,[2,2,2,2,1]))===compact("(Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6"));
 const opening=contracts.find(x=>x.name==="SevenSevenOpeningFacts").text.split(":=")[1].trim();
 check("projection.opening_heads",compact(project(opening,[2,1]))===compact(input.expectedOpeningHeads));
 const producer=contracts.find(x=>x.kind==="accepted_projection_body"),callee=contracts.find(x=>x.kind==="accepted_projection_target_header");
 check("projection.hsix.producer_call",producer.text.includes(projection.exact_call));
 check("projection.hsix.producer_constructor",producer.text.includes(projection.exact_constructor));
 check("projection.hsix.target_type",callee.text.includes(projection.callee.exact_parameter));
 for(const line of projection.current_proof_lines)check("projection.current."+line.trim().split(" ")[1],source.includes(line));
 check("projection.opaque583_tuple",JSON.stringify(cm.get(projection.defining_source583.tuple.module).tuple)===JSON.stringify(projection.defining_source583.tuple));
 check("projection.opaque583_no_full_text_claim",projection.defining_source583.full_text_newly_read===false);
 for(const p of peers){
  check("adopted_peer."+p.target.position+".sha",H.sha256(p.text)===p.target.source_review.sha256);
  check("adopted_peer."+p.target.position+".bytes",H.utf8(p.text).length===p.target.source_review.bytes);
  check("adopted_peer."+p.target.position+".source",H.sha256(bank[p.target.module])===p.target.source_sha256);
 }
 check("adopted_opening_peer.sha",H.sha256(openingPeer)==="487dd00bc75557b0ee3b5d8cf66c79d1049621132c911fc1b2b80a1710f63844");
 return {schema:"p196-seven-seven-preimages-independent-validation/v1",method:"Full-source identity, consumed-contract, actual-word layout, projection and preservation checks; no scalar enumeration or Lean execution.",check_count:checks.length,pass_count:checks.filter(x=>x.pass).length,all_pass:checks.every(x=>x.pass),failures:checks.filter(x=>!x.pass),checks};
}
