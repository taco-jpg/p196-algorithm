"use strict";
return function review(records, H) {
 const recordsByPath=new Map(records.map(r=>[r.path,r]));
 const B=path=>{const r=recordsByPath.get(path);if(!r)throw Error("Missing exact review input: "+path);return r.body;};
 const checks=[];const c=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const P=Function(" function mask(s){\n  let out=s.split(\"\"),b=0,line=false,str=false;\n  for(let i=0;i<s.length;i++){\n   if(line){if(s[i]===\"\\n\")line=false;else out[i]=\" \";continue;}\n   if(b){if(s.slice(i,i+2)===\"/-\"){out[i]=out[i+1]=\" \";b++;i++;}else if(s.slice(i,i+2)===\"-/\"){out[i]=out[i+1]=\" \";b--;i++;}else if(s[i]!==\"\\n\")out[i]=\" \";continue;}\n   if(str){if(s[i]===\"\\\\\"&&i+1<s.length){out[i]=out[i+1]=\" \";i++;}else if(s[i]==='\"'){out[i]=\" \";str=false;}else if(s[i]!==\"\\n\")out[i]=\" \";continue;}\n   if(s.slice(i,i+2)===\"--\"){out[i]=out[i+1]=\" \";line=true;i++;}\n   else if(s.slice(i,i+2)===\"/-\"){out[i]=out[i+1]=\" \";b=1;i++;}\n   else if(s[i]==='\"'){out[i]=\" \";str=true;}\n  }\n  if(b||str)throw Error(\"Unterminated bounded lexical input\");return out.join(\"\");\n }\n function top(s,needle,start=0){\n  let depth=0;const z=mask(s);\n  for(let i=start;i<z.length;i++){if(depth===0&&z.startsWith(needle,i))return i;\n   if(\"([{\".includes(z[i]))depth++;else if(\")]}\".includes(z[i]))depth--;\n   if(depth<0)throw Error(\"Unbalanced top-level input\");\n  }return -1;\n }\n function args(b){\n  const z=mask(b),a=[];let i=0;\n  while(i<z.length){if(/\\s/.test(z[i])){i++;continue;}\n   if(!\"({[\".includes(z[i]))throw Error(\"Unexpected binder: \"+z.slice(i,i+25));\n   let start=i,depth=0;do{if(\"({[\".includes(z[i]))depth++;else if(\")}]\".includes(z[i]))depth--;i++;if(i>z.length)throw Error(\"Unclosed binder\");}while(depth);\n   const group=z.slice(start+1,i-1),colon=top(group,\":\");\n   if(colon<0)throw Error(\"Unnamed bounded binder \"+group);\n   a.push(...group.slice(0,colon).trim().split(/\\s+/).filter(Boolean));\n  }return a;\n }\n function scan(s){\n  const z=mask(s),ns=/^namespace ([^\\s]+)$/m.exec(z)?.[1];\n  if(!ns)throw Error(\"No owner namespace\");\n  const marks=[...z.matchAll(/^(?:(private) )?(def|theorem) ([A-Za-z_][A-Za-z_0-9']*)/gm)];\n  return marks.map((d,i)=>{\n   const start=d.index,next=i+1<marks.length?marks[i+1].index:z.length;\n   const stop=/^(?:#print axioms |end(?: |$))/m.exec(z.slice(start,next));\n   const end=stop?start+stop.index:next,chunk=s.slice(start,end).trim(),pos=top(chunk,\":=\");\n   if(pos<0)throw Error(\"Missing declaration assignment \"+d[3]);\n   const header=chunk.slice(0,pos).trim(),intro=/^(?:private )?(?:def|theorem) [A-Za-z_][A-Za-z_0-9']*/.exec(header)[0];\n   const rest=header.slice(intro.length),colon=top(rest,\":\");\n   if(colon<0)throw Error(\"Missing return type \"+d[3]);\n   const binders=rest.slice(0,colon).trim(),type=rest.slice(colon+1).trim(),as=args(binders);\n   return {name:d[3],kind:d[2],private:!!d[1],qualified:ns+\".\"+d[3],namespace:ns,header,binders,args:as,arity:as.length,type,body:chunk.slice(pos+2).trim(),declaration:chunk};\n  });\n }\n\nreturn {mask,top,args,scan};")();
 const norm=s=>P.mask(s).replace(/\s+/g," ").trim().replace(/\s*([()[\]{}])\s*/g,"$1");
 const clean=d=>{const end=P.mask(d.declaration).trimEnd().length;const declaration=d.declaration.slice(0,end).trimEnd();return {...d,declaration,body:declaration.slice(P.top(declaration,":=")+2).trim()};};
 const scan=s=>P.scan(s).map(clean);
 for(const r of records)c("input identity "+r.path,eq(H.ident(r.body),r.identity));
 const author=JSON.parse(B("author/COMPLETE.json")),receipt=JSON.parse(B("author/RECEIPT.json"));
 c("author complete receipt binding",eq(H.ident(B("author/COMPLETE.json")),receipt.complete));
 c("author literal 26 members",author.record_count===26&&author.records.length===26&&receipt.record_count===26);
 for(const r of author.records)c("author member "+r.path,eq(H.ident(r.body),r.identity));
 const members=new Map(author.records.map(r=>[r.path,r]));
 const A=path=>{if(!members.has(path))throw Error("Missing author member "+path);return members.get(path).body;};
 const raw=A("sources/P196/Direct196Nongrowth/TwoEntryTenEightAcceptedAncestorPorts.lean");
 const actual=A("sources/P196/Direct196Nongrowth/TwoEntryActualTenEightAcceptedAncestors.lean");
 const parentRaw=A("references/TwoEntryTenEightFirstExitCore.lean");
 const parentActual=A("references/TwoEntryActualTenEightFirstExit.lean");
 const sameA=A("references/TwoEntryTenAcceptedPrefixCore.lean");
 const supplier=A("references/Actual196FourteenSourceEighteenZeroReturn.lean");
 const structure=A("references/Actual196FourteenSourceEighteenZeroReturnStructure.lean");
 const parentAudit=B("references/PARENT_FULL_188_1425.lean");
 const api=JSON.parse(A("FULL_API.json")),inv=JSON.parse(A("EXACT_ADDITIVE_INVERSE.json"));
 const dep=JSON.parse(A("DEPENDENCY_DELTA.json")),premises=JSON.parse(A("SAME_WITNESS_PREMISE_MAP.json"));
 const rd=scan(raw),ad=scan(actual),prd=scan(parentRaw),pad=scan(parentActual),sd=scan(supplier),std=scan(structure),sad=scan(sameA);
 const rp=rd.filter(d=>!d.private),ap=ad.filter(d=>!d.private),pub=[...rp,...ap];
 const get=(ds,name)=>{const x=ds.find(d=>d.name===name);if(!x)throw Error("Missing declaration "+name);return x;};
 const imported=[get(sad,"same_actual_one_ten_predecessor"),get(sd,"TenEighteenToFourteenHistory"),get(sd,"actual_ten_eighteen_to_fourteen"),get(std,"SameNongrowingFourStep")];
 c("selected exact source pair",H.ident(raw).git_blob==="ea92e468931fd9d7908256835b60e8335e41ea65"&&H.ident(actual).git_blob==="d75c6d578f326da5cd7b3dc039db682cc36d23cd");
 c("corrected inherited sources",H.ident(parentRaw).git_blob==="d69310daf476c952e87fba3d1a15b2b35293538a"&&H.ident(parentActual).git_blob==="1454548c70b454a8bdd94738696bb28046a4ba05");
 c("raw public 3 and 23",rp.length===3&&rp.reduce((s,d)=>s+d.arity,0)===23);
 c("Actual public 4 and 29",ap.length===4&&ap.reduce((s,d)=>s+d.arity,0)===29);
 c("public 7 and 52",pub.length===7&&pub.reduce((s,d)=>s+d.arity,0)===52);
 c("additional imported 4 and 35",imported.length===4&&imported.reduce((s,d)=>s+d.arity,0)===35);
 for(const [label,source]of [["raw",raw],["Actual",actual]]){
  const lex=P.mask(source);
  c(label+" strict source options",lex.includes("set_option autoImplicit false")&&lex.includes("set_option Elab.async false"));
  c(label+" no proof escapes",!/\b(?:sorry|admit|unsafe|native_decide)\b|^\s*axiom\s/m.test(lex));
  c(label+" no reserved prefix binder",!/\b(?:have|let)\s+prefix\s*:|\(prefix\s*:/.test(lex));
  const decls=scan(source);
  for(const d of decls){
   const identifiers=(P.mask(d.binders+"\n"+d.type+"\n"+d.body).match(/[A-Za-z_][A-Za-z0-9_']*/g)||[]);
   c(label+" declaration binders occur "+d.name,d.args.every(a=>a.startsWith("_")||identifiers.filter(x=>x===a).length>=2));
  }
 }
 for(const [decls,records,name]of [[pub,api.new_public,"public"],[imported,api.additional_imported,"imported"]]){
  c(name+" API exact ordered names",eq(decls.map(d=>d.qualified),records.map(d=>d.qualified)));
  for(let i=0;i<decls.length;i++){
   const d=decls[i],r=records[i];
   c(name+" complete API header "+d.name,norm(d.header)===norm(r.header)&&eq(d.args,r.args)&&d.arity===r.arity);
   c(name+" complete API type "+d.name,norm(d.type)===norm(r.type));
   c(name+" complete API body "+d.name,norm(d.body)===norm(r.body));
  }
 }
 function audits(source) {
  const out=[],positions=[...source.matchAll(/^example\b/gm)].map(m=>m.index);
  const queries=[...source.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(m=>m[1]);
  for(const at of positions){
   const rest=source.slice(at+7),command=/^(?:example\b|#print\b|open\b|set_option\b|namespace\b|end\b|import\b)/m.exec(rest);
   const s=rest.slice(0,command?command.index:rest.length).trim();
   const ps=[...s.matchAll(/:=\s*by\b/g)];if(!ps.length)throw Error("Example lacks explicit proof boundary");
   const marker=ps[ps.length-1],head=s.slice(0,marker.index).trim(),colon=P.top(head,":");
   if(colon<0)throw Error("Example missing public type");
   const binders=head.slice(0,colon).trim(),type=head.slice(colon+1).trim(),proof=s.slice(marker.index+marker[0].length).trim();
   out.push({binders,args:P.args(binders),type,proof,query:queries[out.length]});
  }
  if(out.length!==queries.length)throw Error("Bounded audit assertion/query cardinality mismatch");
  return out;
 }
 function bodyAudit(x){
  const proof=norm(x.proof);
  return proof==="exact Iff.rfl"||proof==="exact rfl"||proof.startsWith("constructor ")||/^funext\b[\s\S]*rfl$/.test(proof);
 }
 const auditPaths={raw:"audits/RAW_PUBLIC_3_23.lean",actual:"audits/ACTUAL_PUBLIC_4_29.lean",public:"audits/NEW_PUBLIC_7_52.lean",imported:"audits/ADDITIONAL_IMPORTED_4_35.lean",full:"audits/FULL_PUBLIC_IMPORTED_199_1512.lean"};
 const sets={raw:rp,actual:ap,public:pub,imported};
 const inventories={};
 for(const [label,path]of Object.entries(auditPaths)){
  const text=A(path),xs=audits(text);
  inventories[label]={assertions:xs.length,arguments:xs.reduce((s,x)=>s+x.args.length,0),body_checks:xs.filter(bodyAudit).length,queries:[...text.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].length};
  if(sets[label]){
   const ds=sets[label];c(label+" exact assertion count",xs.length===ds.length);
   c(label+" imported own module",/^import P196\.Direct196Nongrowth\.TwoEntry(?:TenEightAcceptedAncestorPorts|ActualTenEightAcceptedAncestors)$/m.test(text));
   for(let i=0;i<ds.length;i++){
    const d=ds[i],x=xs[i],expectedType=d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔ ("+d.body+")":d.type;
    c(label+" full binders "+d.name,norm(x.binders)===norm(d.binders)&&eq(x.args,d.args));
    c(label+" full type/body "+d.name,norm(x.type)===norm(expectedType));
    c(label+" exact call/body proof "+d.name,norm(x.proof)===(d.kind==="def"?"exact Iff.rfl":"exact "+d.qualified+" "+d.args.join(" ")));
    c(label+" exact axiom query "+d.name,x.query===d.qualified);
   }
  }
 }
 const oldAudit=audits(parentAudit),fullAudit=audits(A(auditPaths.full));
 inventories.parent={assertions:oldAudit.length,arguments:oldAudit.reduce((s,x)=>s+x.args.length,0),body_checks:oldAudit.filter(bodyAudit).length};
 c("full 199 assertions 1512 arguments 108 bodies",inventories.full.assertions===199&&inventories.full.arguments===1512&&inventories.full.body_checks===108&&inventories.full.queries===199);
 c("parent 188 assertions 1425 arguments 103 bodies",inventories.parent.assertions===188&&inventories.parent.arguments===1425&&inventories.parent.body_checks===103);
 c("full exact ordered old/new/imported queries",eq(fullAudit.map(x=>x.query),[...oldAudit.map(x=>x.query),...pub.map(d=>d.qualified),...imported.map(d=>d.qualified)]));
 c("full inherited 188 assertions exact",eq(fullAudit.slice(0,188),oldAudit));
 c("full new 7 assertions exact",eq(fullAudit.slice(188,195),audits(A(auditPaths.public))));
 c("full imported 4 assertions exact",eq(fullAudit.slice(195),audits(A(auditPaths.imported))));
 c("all 199 queries unique",new Set(fullAudit.map(x=>x.query)).size===199);
 function patch(text,spans,reverse=false){
  for(const p of (reverse?[...spans].reverse():spans)){
   const from=reverse?p.after:p.before,to=reverse?p.before:p.after;
   if(text.slice(p.offset,p.offset+from.length)!==from)throw Error("Exact offset mismatch "+p.offset);
   text=text.slice(0,p.offset)+to+text.slice(p.offset+from.length);
  }return text;
 }
 c("full audit exact forward inverse",patch(parentAudit,inv.full_parent_audit.ordered_spans)===A(auditPaths.full)&&patch(A(auditPaths.full),inv.full_parent_audit.ordered_spans,true)===parentAudit);
 c("full audit before/after identities",eq(H.ident(parentAudit),inv.full_parent_audit.before)&&eq(H.ident(A(auditPaths.full)),inv.full_parent_audit.after));
 c("source delta additive only",inv.replacement_files.length===0&&inv.added_files.length===2);
 for(const f of inv.added_files)c("added source whole identity "+f.path,f.before===null&&f.after===A("sources/"+f.path)&&eq(H.ident(f.after),f.identity));
 for(const item of inv.parent_definition_insertions){
  const p=get(pad,item.parent.split(".").pop()),d=get(ad,item.child.split(".").pop());
  c("literal parent body retained "+p.name,item.literal_parent_body===p.body&&item.child_body===d.body&&d.body.slice(item.offset,item.offset+p.body.length)===p.body);
  c("parent body owner "+p.name,eq(H.ident(parentActual),item.parent_owner));
 }
 for(const item of inv.literal_private_helpers){
  const p=get(prd,item.name),d=get(rd,item.name);
  c("literal private helper "+item.name,p.declaration===d.declaration&&item.parent_declaration===p.declaration&&item.child_declaration===d.declaration);
  c("private helper complete API "+item.name,api.private_helpers.some(x=>x.name===d.name&&norm(x.header)===norm(d.header)&&norm(x.body)===norm(d.body)));
 }
 const enrich=get(ad,"enrich_same_ten_eight_accepted"),root=get(ad,"retain_same_ten_eight_accepted");
 const oldRoot=get(pad,"retain_same_ten_eight");
 c("original nine exact binders",root.binders===oldRoot.binders&&root.arity===9&&api.original_nine.parent===root.binders&&api.original_nine.successor===root.binders&&api.original_nine.additional_caller_premises===0);
 c("parent theorem invoked once",root.body.split("retain_same_ten_eight t P d p g ht old fourth start").length===2);
 c("SAME q3 conditional supplied from parent",root.body.includes("enrich_same_ten_eight_accepted t W P w d p g (eight q10)"));
 function flat(s){s=s.trim();if(P.mask(s).trimStart().startsWith("∃")){const comma=P.top(s,",");return P.mask(s.slice(0,comma)).replace(/^\s*∃/,"").trim().split(/\s+/).map(name=>({kind:"witness",name})).concat(flat(s.slice(comma+1)));}const and=P.top(s,"∧");return and<0?[{kind:"field",type:s}]:[{kind:"field",type:s.slice(0,and).trim()},...flat(s.slice(and+1))];}
 const fields=[];
 for(const [oldName,childName,d,retained,extras]of [
  ["TenEightPhaseAt","TenEightAcceptedPhaseAt",enrich,"retained",["selected.1","selected.2","b","K","bRecord","c","H","cRecord","accepted"]],
  ["ActualTenEightHistory","ActualTenEightAcceptedHistory",root,"parent",["enrich"]]
 ]){
  const original=get(pad,oldName),child=get(ad,childName);
  const pat=/rcases (?:history|selected) with\s*⟨([\s\S]*?)⟩/.exec(d.body)[1].split(",").map(x=>x.trim());
  const fs=flat(original.body);
  const last=/exact ⟨([\s\S]*?)⟩\s*$/.exec(d.body)[1].split(",").map(x=>x.trim());
  c(oldName+" entire old predicate first",child.body.startsWith(oldName+" "+original.args.join(" ")+" ∧"));
  c(oldName+" full old body remains literal",child.body.includes(original.body));
  c(oldName+" exact destructure count",pat.length===fs.length);
  c(oldName+" all fields reconstructed in order",eq(last,[retained,...pat,...extras]));
  for(let i=0;i<fs.length;i++)if(fs[i].kind==="witness")c(oldName+" SAME witness "+fs[i].name,pat[i]===fs[i].name);
  fields.push({owner:oldName,destructured:pat.length,reconstructed:last.length,fields:fs.map((f,i)=>({binder:pat[i],...f}))});
 }
 const body=enrich.body;
 c("accepted input uses SAME r a",body.includes("(t - 8) M L r a (by omega) hr sameCanonical prefixR"));
 c("SAME time rewrite exact",body.includes("have previousTime : (t - 8) - 1 = t - 9 := by omega")&&body.includes("simpa only [previousTime] using ha"));
 c("old width ports supplied",body.includes("have lowerA : 7 ≤ L := joined.1")&&body.includes("have widthAM : L + 1 = M := ports.2.2.2.1"));
 c("provider fixed z u v on actual a",body.includes("(t - 9) L 1 1 1 a (by omega) (by decide) (by decide) (by decide)\n    (by decide) ha prefixA"));
 c("complete B C original records retained",body.includes("b, K, bRecord, c, H, cRecord, accepted")&&body.includes("rcases bData with ⟨hb, widthB, nextB, mapB, endB, rowA, rowB, noOverflow⟩"));
 c("canonical B supplies admissibility",body.includes("NormalizationBridge.canonical_admissible _ _ _ hb"));
 c("three exact B width transports",body.includes("simpa only [widthB] using original")&&body.includes("simpa only [widthB] using endB")&&body.includes("simpa only [widthB] using mapB i hi"));
 c("phase zero derived not assumed",body.includes("intro q8")&&body.includes("rcases next with ⟨_, low, _⟩ | ⟨bad, _, _⟩")&&body.includes("rw [zero] at joinedZero"));
 c("raw incoming all eight fields supplied",body.includes("⟨admissibleB, terminalB, columnsB, b0, b1, b2, b3, a3⟩"));
 c("raw selected all SAME rows",body.includes("(columnSum a L) (columnSum r M) (columnSum u U) (columnSum v V)\n      (columnSum w W) (columnSum d P) p g (columnSum b K)"));
 c("incoming port suffix exact",body.includes("system joinedZero incoming\n    exact high.2.2"));
 const fourth=get(rd,"accepted_incoming_fourth_nonzero"),high=get(rd,"eight_entry_accepted_high_fifth");
 c("fourth true complete same cell",fourth.body.includes("actual_ng_cell L b 4 ab terminal room")&&fourth.body.includes("rw [low4, back4] at fourth"));
 c("third reflected cut from true cell",fourth.body.includes("actual_ng_cell L b 3 ab terminal (by omega)")&&fourth.body.includes("rw [b3, a3, low3, low4] at third"));
 c("all raw hypotheses retained first",high.type.startsWith("EightEntrySystem L W P a r u v q h p g ∧\n    GrowingTenJoin L 0 a r u ∧ EightAcceptedIncoming L a b ∧"));
 c("true a carry bounded",high.body.includes("carry_bounded a L aa.2.2.1")&&high.body.includes("carry a 5 ≤ 1 := abit 5"));
 c("complete correlated low high branches",high.body.includes("rcases branches with ⟨_, low | high⟩ | ⟨bad, _, _, _⟩"));
 c("true reflected r carry bound",high.body.includes("carry_bounded r W ar.2.2.1 (W - 6) (by omega)"));
 c("u15 retained exact consequence",high.type.includes("(u 5 = 15 → r 5 = 7 ∧ a 5 = 16)")&&actual.includes("(columnSum u U 5 = 15 →\n                columnSum r M 5 = 7 ∧ columnSum a L 5 = 16)"));
 c("no forbidden unconditional u15 exclusion",!actual.includes("columnSum u U 5 ≠ 15")&&!raw.includes("u 5 ≠ 15"));
 const plan=JSON.parse(B("references/ORIGINAL_PROVIDER_PLAN.json"));
 for(const item of dep.historical_selected_records){
  const original=plan.providers[item.module],selected={...item};delete selected.module;
  c("historical full record "+item.module,eq(original,selected));
  c("historical scope "+item.module,original.origin==="HISTORICAL_RESEARCH_THREE_GATES_RESTORE_ONLY"&&original.evidence.new_proof_actions===0&&original.evidence.new_admission===false);
 }
 c("defining owner exact",H.ident(structure).git_blob==="618e22904cdfe5b1c7b977622368ec87ecc10c6d"&&plan.providers["P196.Actual196FourteenSourceEighteenZeroReturnStructure"].source.git_blob===H.ident(structure).git_blob);
 c("supplier exact historical source",plan.providers["P196.Actual196FourteenSourceEighteenZeroReturn"].source.git_blob===H.ident(supplier).git_blob);
 c("new SAME a core remains uncompiled",api.supplier.same_a_status==="SOURCE_ONLY_UNCOMPILED");
 c("dependency exact five direct imports",dep.new_direct_edges===5&&eq(dep.new_nodes[0].imports,[...raw.matchAll(/^import (\S+)$/gm)].map(m=>m[1]))&&eq(dep.new_nodes[1].imports,[...actual.matchAll(/^import (\S+)$/gm)].map(m=>m[1])));
 c("premise record no new caller or removed field",premises.new_caller_premises.length===0&&premises.discarded_parent_fields.length===0&&eq(premises.caller,root.args));
 return {schema:"p196.q4-eight-accepted-ancestors.independent-checks.v1",method:"Pure JavaScript text, DATA, API and inverse comparisons; no Lean elaboration or execution",checks,passed:checks.filter(x=>x.pass).length,total:checks.length,failed:checks.filter(x=>!x.pass),inventories,field_joins:fields,scope:{source_only:true,native:0,host:0,provider_proof:0,ref:0}};
};