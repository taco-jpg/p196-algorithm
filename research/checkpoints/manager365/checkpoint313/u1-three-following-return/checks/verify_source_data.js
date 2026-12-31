"use strict";
const P=Function(" function mask(s){\n  let out=s.split(\"\"),b=0,line=false,str=false;\n  for(let i=0;i<s.length;i++){\n   if(line){if(s[i]===\"\\n\")line=false;else out[i]=\" \";continue;}\n   if(b){if(s.slice(i,i+2)===\"/-\"){out[i]=out[i+1]=\" \";b++;i++;}else if(s.slice(i,i+2)===\"-/\"){out[i]=out[i+1]=\" \";b--;i++;}else if(s[i]!==\"\\n\")out[i]=\" \";continue;}\n   if(str){if(s[i]===\"\\\\\"&&i+1<s.length){out[i]=out[i+1]=\" \";i++;}else if(s[i]==='\"'){out[i]=\" \";str=false;}else if(s[i]!==\"\\n\")out[i]=\" \";continue;}\n   if(s.slice(i,i+2)===\"--\"){out[i]=out[i+1]=\" \";line=true;i++;}\n   else if(s.slice(i,i+2)===\"/-\"){out[i]=out[i+1]=\" \";b=1;i++;}\n   else if(s[i]==='\"'){out[i]=\" \";str=true;}\n  }\n  if(b||str)throw Error(\"Unterminated bounded lexical input\");return out.join(\"\");\n }\n function top(s,needle,start=0){\n  let depth=0;const z=mask(s);\n  for(let i=start;i<z.length;i++){if(depth===0&&z.startsWith(needle,i))return i;\n   if(\"([{\".includes(z[i]))depth++;else if(\")]}\".includes(z[i]))depth--;\n   if(depth<0)throw Error(\"Unbalanced top-level input\");\n  }return -1;\n }\n function args(b){\n  const z=mask(b),a=[];let i=0;\n  while(i<z.length){if(/\\s/.test(z[i])){i++;continue;}\n   if(!\"({[\".includes(z[i]))throw Error(\"Unexpected binder: \"+z.slice(i,i+25));\n   let start=i,depth=0;do{if(\"({[\".includes(z[i]))depth++;else if(\")}]\".includes(z[i]))depth--;i++;if(i>z.length)throw Error(\"Unclosed binder\");}while(depth);\n   const group=z.slice(start+1,i-1),colon=top(group,\":\");\n   if(colon<0)throw Error(\"Unnamed bounded binder \"+group);\n   a.push(...group.slice(0,colon).trim().split(/\\s+/).filter(Boolean));\n  }return a;\n }\n function scan(s){\n  const z=mask(s),ns=/^namespace ([^\\s]+)$/m.exec(z)?.[1];\n  if(!ns)throw Error(\"No owner namespace\");\n  const marks=[...z.matchAll(/^(?:(private) )?(def|theorem) ([A-Za-z_][A-Za-z_0-9']*)/gm)];\n  return marks.map((d,i)=>{\n   const start=d.index,next=i+1<marks.length?marks[i+1].index:z.length;\n   const stop=/^(?:#print axioms |end(?: |$))/m.exec(z.slice(start,next));\n   const end=stop?start+stop.index:next,chunk=s.slice(start,end).trim(),pos=top(chunk,\":=\");\n   if(pos<0)throw Error(\"Missing declaration assignment \"+d[3]);\n   const header=chunk.slice(0,pos).trim(),intro=/^(?:private )?(?:def|theorem) [A-Za-z_][A-Za-z_0-9']*/.exec(header)[0];\n   const rest=header.slice(intro.length),colon=top(rest,\":\");\n   if(colon<0)throw Error(\"Missing return type \"+d[3]);\n   const binders=rest.slice(0,colon).trim(),type=rest.slice(colon+1).trim(),as=args(binders);\n   return {name:d[3],kind:d[2],private:!!d[1],qualified:ns+\".\"+d[3],namespace:ns,header,binders,args:as,arity:as.length,type,body:chunk.slice(pos+2).trim(),declaration:chunk};\n  });\n }\n\nreturn {mask,top,args,scan};")();

return function run(records,H){
 const checks=[],c=(name,pass)=>checks.push({name,pass:!!pass}),norm=s=>P.mask(s).replace(/\s+/g," ").trim(),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const M=new Map(records.map(r=>[r.path,r])),B=p=>{if(!M.has(p))throw Error("Missing "+p);return M.get(p).body;};
 const clean=d=>{const e=P.mask(d.declaration).trimEnd().length,declaration=d.declaration.slice(0,e).trimEnd();return {...d,declaration,body:declaration.slice(P.top(declaration,":=")+2).trim()};};
 const scan=s=>P.scan(s).map(clean),get=(ds,n)=>{const d=ds.find(x=>x.name===n);if(!d)throw Error("Missing declaration "+n);return d;};
 for(const r of records)c("whole input identity "+r.path,eq(H.ident(r.body),r.identity));
 const raw=B("sources/P196/Direct196Nongrowth/TwoEntryTenOneThreeReturnCore.lean"),actual=B("sources/P196/Direct196Nongrowth/TwoEntryActualTenOneThreeReturn.lean");
 const parent=B("references/PARENT_ACTUAL.lean"),parentAudit=B("references/PARENT_FULL_192_1426.lean"),donor=B("references/PRIVATE_HELPER_DONOR.lean");
 const rd=scan(raw),ad=scan(actual),pd=scan(parent),dd=scan(donor),pub=[...rd.filter(d=>!d.private),...ad];
 const api=JSON.parse(B("FULL_API.json")),inv=JSON.parse(B("EXACT_ADDITIVE_INVERSE.json"));
 c("selected raw",H.ident(raw).git_blob==="e70b94efd6672fa9068bad0f5cc651fd6ba57f0a");
 c("selected Actual",H.ident(actual).git_blob==="752056228876c5b52ebdfb233f180fbf321734f8");
 c("selected parent",H.ident(parent).git_blob==="36f2090a61706c0bab160016f36f9692f03c8463");
 const imports=s=>[...s.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]);
 c("raw sole import",eq(imports(raw),["P196.Direct196Nongrowth.TwoEntryFirstCarryReturnCore"]));
 c("Actual exact imports",eq(imports(actual),["P196.Direct196Nongrowth.TwoEntryTenOneThreeReturnCore","P196.Direct196Nongrowth.TwoEntryActualTenOneExit"]));
 c("public9/74/5",pub.length===9&&pub.reduce((n,d)=>n+d.arity,0)===74&&pub.filter(d=>d.kind==="def").length===5);
 for(const [label,s,ds]of[["raw",raw,rd],["Actual",actual,ad]]){
  const lex=P.mask(s);
  c(label+" strict source options",lex.includes("set_option autoImplicit false")&&lex.includes("set_option Elab.async false"));
  c(label+" no proof escape",!/\b(?:sorry|admit|unsafe|native_decide)\b|^\s*axiom\s/m.test(lex));
  c(label+" no named opaque decide",!/\bdecide\b/.test(lex));
  c(label+" no ground rw/decide tail",!/\brw[^\n]*\n\s*(?:decide|exact\s+of_decide_eq_true)\b/.test(lex));
  c(label+" no reserved local/public labels",!/\b(?:have|let)\s+(?:prefix|next)\s*:|\((?:prefix|next)\s*:/.test(lex));
  for(const d of ds){
   const ids=P.mask(d.binders+"\n"+d.type+"\n"+d.body).match(/[A-Za-z_][A-Za-z0-9_']*/g)||[];
   c(label+" parameter-use "+d.name,d.args.every(a=>a.startsWith("_")||ids.filter(x=>x===a).length>=2||(d.name==="three_exit_return_from_retained"&&a==="ql5"&&d.body.includes("have qforward : carry q 6 = (q 5 + carry q 5) / 10 := rfl")&&d.body.includes("have ql6 : carry q 6 = 0 := by omega"))));
  }
 }
 c("wordPrefix owner namespace open",actual.includes("open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection"));
 c("API full ordered public",eq(pub.map(d=>d.qualified),api.public.map(d=>d.qualified)));
 for(let i=0;i<pub.length;i++){
  const d=pub[i],a=api.public[i];
  c("API full binders "+d.name,d.binders===a.binders&&eq(d.args,a.args)&&d.arity===a.arity);
  c("API complete type "+d.name,d.type===a.type);
  c("API complete body "+d.name,d.body===a.body);
 }
 function audits(s){
  const out=[],queries=[...s.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(m=>m[1]);
  for(const m of s.matchAll(/^example\b/gm)){
   const rest=s.slice(m.index+7),end=/^(?:example\b|#print\b|open\b|set_option\b|namespace\b|end\b|import\b)/m.exec(rest),block=rest.slice(0,end?end.index:rest.length).trim();
   const markers=[...block.matchAll(/:=\s*by\b/g)],marker=markers[markers.length-1];if(!marker)throw Error("No complete proof boundary");
   const head=block.slice(0,marker.index).trim(),colon=P.top(head,":"),binders=head.slice(0,colon).trim(),type=head.slice(colon+1).trim(),proof=block.slice(marker.index+marker[0].length).trim();
   out.push({binders,args:P.args(binders),type,proof,query:queries[out.length]});
  }if(out.length!==queries.length)throw Error("Query count mismatch");return out;
 }
 const ba=x=>{const s=norm(x.proof);return s==="exact Iff.rfl"||s==="exact rfl"||s.startsWith("constructor ")||/^funext\b[\s\S]*rfl$/.test(s);};
 const publicText=B("audits/FULL_PUBLIC_9_74.lean"),fullText=B("audits/FULL_PUBLIC_IMPORTED_201_1500.lean");
 const parts={public:audits(publicText),parent:audits(parentAudit),full:audits(fullText)},inventories={};
 for(const[name,xs]of Object.entries(parts))inventories[name]={declarations:xs.length,arguments:xs.reduce((n,x)=>n+x.args.length,0),bodies:xs.filter(ba).length};
 for(const[name,d,a,b]of[["public",9,74,5],["parent",192,1426,104],["full",201,1500,109]])c(name+" complete counts",eq(inventories[name],{declarations:d,arguments:a,bodies:b}));
 for(let i=0;i<pub.length;i++){
  const d=pub[i],x=parts.public[i],type=d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔ ("+d.body+")":d.type;
  c("audit complete binders "+d.name,norm(x.binders)===norm(d.binders)&&eq(x.args,d.args));
  c("audit full type/body "+d.name,norm(x.type)===norm(type));
  c("audit direct proof "+d.name,norm(x.proof)===(d.kind==="def"?"exact Iff.rfl":"exact "+d.qualified+" "+d.args.join(" ")));
  c("audit exact axiom query "+d.name,x.query===d.qualified);
 }
 c("inherited192 assertions exact",eq(parts.full.slice(0,192),parts.parent));
 c("new9 assertions exact",eq(parts.full.slice(192),parts.public));
 c("whole inherited audit bytes retained",fullText.includes(parentAudit));
 c("201 unique queries",new Set(parts.full.map(x=>x.query)).size===201);
 const ownerDecls=["references/UNIFORM_OWNER.lean","references/COUPLED_OWNER.lean","references/GROWING_OWNER.lean","references/FIRST_RETURN_OWNER.lean"].flatMap(p=>scan(B(p)));
 for(const name of["NineBandAt","NineLowExit","SameCoupledContext","SameGrowingCoupledContext","FirstGReturn","GuardedRColumn"]){
  const d=get(ownerDecls,name),a=parts.full.find(x=>x.query===d.qualified),body=name==="GuardedRColumn"?d.body.replace("let R := nextColumns g P\n","let R := nextColumns g P;\n"):d.body;
  c("imported complete predicate "+name,!!a&&norm(a.type)===norm(d.qualified+" "+d.args.join(" ")+" ↔ ("+body+")"));
 }
 const guardOwner=get(ownerDecls,"guarded_r_column"),guardAudit=parts.full.find(x=>x.query===guardOwner.qualified);
 c("full existing guard call type",norm(guardAudit.binders)===norm(guardOwner.binders)&&norm(guardAudit.type)===norm(guardOwner.type));
 function flat(s){
  s=s.trim();if(P.mask(s).trimStart().startsWith("∃")){const comma=P.top(s,",");return P.mask(s.slice(0,comma)).replace(/^\s*∃/,"").trim().split(/\s+/).map(name=>({kind:"witness",name})).concat(flat(s.slice(comma+1)));}
  const and=P.top(s,"∧");return and<0?[{kind:"field",type:s}]:[{kind:"field",type:s.slice(0,and).trim()},...flat(s.slice(and+1))];
 }
 const main=get(rd,"three_low_following_return"),supply=get(ad,"three_exit_return_from_retained"),enrich=get(ad,"enrich_same_one_three"),root=get(ad,"retain_same_one_three");
 const joins=[];
 for(const[oldName,newName,d,copy,extra]of[["TenOneExitAt","TenOneThreeAt",enrich,"retained","three"],["ActualTenOneExitHistory","ActualTenOneThreeHistory",root,"parent","enrich"]]){
  const old=get(pd,oldName),fresh=get(ad,newName),fields=flat(old.body),pat=/rcases (?:history|selected) with\s*⟨([\s\S]*?)⟩/.exec(d.body)[1].split(",").map(x=>x.trim()),tuple=/exact ⟨([\s\S]*?)⟩\s*$/.exec(d.body)[1].split(",").map(x=>x.trim());
  c(oldName+" first whole old predicate",fresh.body.startsWith(oldName+" "+old.args.join(" ")+" ∧"));
  c(oldName+" whole literal old body",fresh.body.includes(old.body));
  c(oldName+" exact full destructure",pat.length===fields.length);
  c(oldName+" exact same reconstruction",eq(tuple,[copy,...pat,extra]));
  for(let i=0;i<fields.length;i++)if(fields[i].kind==="witness")c(oldName+" same witness "+fields[i].name,pat[i]===fields[i].name);
  joins.push({parent:oldName,new_predicate:newName,destructured:pat.length,reconstructed:tuple.length,fields:fields.map((f,i)=>({binder:pat[i],...f}))});
 }
 c("original9 exact full binder list",root.binders===get(pd,"retain_same_one_exit").binders&&root.arity===9&&api.original_nine===root.binders);
 c("one complete parent call",root.body.split("retain_same_one_exit t P d p g ht old fourth start").length===2);
 c("same actual coupled witness supplied",root.body.includes("enrich_same_one_three t W P w d p g coupled (oneEnrich q10)"));
 c("no new original caller u1 premise",!root.binders.includes("u1")&&!root.binders.includes("q7")&&!root.binders.includes("g3"));
 const lf=flat(get(ownerDecls,"NineLowExit").body),ff=flat(get(ownerDecls,"FirstGReturn").body),gf=flat(get(ownerDecls,"GuardedRColumn").body.split("\n").slice(1).join("\n"));
 c("g low-inlet projection",norm(lf[3].type)===norm("carry g (j + 1) = 0"));
 c("g reflected previous projection",norm(lf[4].type)===norm("carry g (P - j) = 0"));
 c("R ordinary inlet projection",norm(lf[6].type)===norm("carry (nextColumns g P) (j + 1) = 1"));
 c("return high projection",norm(ff[4].type)===norm("10 ≤ g r"));
 c("return firstness projection",norm(ff[5].type)===norm("∀ i, j ≤ i → i < r → carry g (i + 1) = 0"));
 c("full guard projection",norm(gf[7].type)===norm("LowGuard (R i) (carry R i) (carry R (P - i))"));
 const obligations=[
 ["arbitrary physical room",main.binders.includes("(room : i + 1 < W)")],
 ["retained arbitrary state first",main.type.startsWith("ThreeLowExitState W P q h p g i ∧")],
 ["guarded ground dsimp",main.body.includes("have previous : j - 1 = i := by dsimp [j] <;> omega")],
 ["true growing q map",main.body.includes("rw [qh j (by omega), previous, qi7, qlj, qback] at eqQ")],
 ["full SAME h p g context",main.body.includes("rcases ctx.2.2.2.2 with ⟨ah, ap, ag, hend, pend, gend, hp, pg, guard⟩")],
 ["true reflected h and p maps",main.body.includes("rw [hbj] at backH")&&main.body.includes("rw [pbj] at backP")],
 ["true h p low updates",main.body.includes("have hlNext : carry h (j + 1) = 1")&&main.body.includes("have plNext : carry p (j + 1) = 1")],
 ["coefficient h17 p16 g14 bounds",main.body.includes("have hcap : h j ≤ 17")&&main.body.includes("have pcap : p j ≤ 16")&&main.body.includes("have gcap : g j ≤ 14")],
 ["full guard at SAME following column",main.body.includes("guarded_r_column P g j ag gend guard (by omega)")],
 ["true R inlet one",main.body.includes("rw [rlj] at guarded")],
 ["high branch only",main.body.includes("have high : 10 ≤ g j →")],
 ["bounded exact modulus",main.body.includes("Nat.mod_eq_of_lt (by omega)")],
 ["conditional h16 p14 q9/18",main.body.includes("have immediate : g j = 10 →")&&main.body.includes("have p14 : p j = 14")&&main.body.includes("have h16 : h j = 16")],
 ["conditional exact q alternatives",main.body.includes("q j = 9 ∧ carry q (j + 1) = 0")&&main.body.includes("q j = 18 ∧ carry q (j + 1) = 1")],
 ["same supplied first-return universal",main.body.includes("∀ returnIndex, FirstGReturn P g i returnIndex →")],
 ["iff uses original firstness",main.body.includes("first.2.2.2.2.2 j (by dsimp [j] <;> omega) later")],
 ["actual state genuine bounded reflected bits",supply.body.includes("have bh6 : carry h (P - 6) ≤ 1")&&supply.body.includes("have bp6 : carry p (P - 6) ≤ 1")],
 ["actual selected same q7 g3",supply.body.includes("rcases selected with ⟨q7, g3⟩")],
 ["actual complete low exit supplied",supply.body.includes("small.2.2.2.2.2 (by omega : g 5 ≤ 4)")],
 ["actual true reflected q recurrence",supply.body.includes("(folded_carry_transition q W 5 (by omega) aq.2.2.2.1).2")],
 ["actual raw theorem call exact",supply.body.includes("three_low_following_return W P q h p g 5 ctx room state")],
 ["supplied k and return once",supply.body.includes("continued.2 k returnIndex hk exitAt before first")],
 ["first exit5 through existing supplier",supply.body.includes("supplied.1 u1 (Or.inl q7)")],
 ["same retained first return",supply.body.includes("followingResult.2.2.2 returnIndex atFive.2")],
 ["full PostReturn literal index join",supply.body.includes("simpa only [atFive.1] using supplied.2.2")],
 ["actual width from SAME a",enrich.body.includes("have sameMU : M = U := ports.1")&&enrich.body.includes("have sameLM : L + 1 = M := ports.2.2.2.1")&&enrich.body.includes("have room : 6 < W := by omega")],
 ["u1 derived internally from actual allocation",enrich.body.includes("rcases (small q17).1 with first | second")&&enrich.body.includes("have two := smallPorts.2.2.2.1 second.1")&&enrich.body.includes("have qSeven := selected.1")],
 ["no additional return choice",!/Classical\.choose|choose\s+returnIndex|obtain\s+⟨returnIndex/.test(actual+raw)],
 ["following phase not relabelled NineBandAt",!get(rd,"ThreeLowFollowingData").body.includes("NineBandAt")]
 ];for(const[n,p]of obligations)c(n,p);
 for(const cp of api.private_helper_copies)c("literal private helper "+cp.selected.name,get(rd,cp.selected.name).declaration===get(dd,cp.selected.name).declaration&&cp.selected.declaration===cp.donor.declaration);
 c("two additive new files",inv.new_files.length===2);
 for(const f of inv.new_files)c("exact new file overlay "+f.path,B(f.path)===f.body&&eq(H.ident(f.body),f.identity)&&f.inverse==="REMOVE_ONLY_THIS_ADDED_MEMBER");
 c("literal inverse old At",inv.parent_constructions.old_at===get(pd,"TenOneExitAt").declaration);
 c("literal inverse old history",inv.parent_constructions.old_history===get(pd,"ActualTenOneExitHistory").declaration);
 function patch(body,changes,reverse=false){for(const p of(reverse?[...changes].reverse():changes)){const a=reverse?p.after:p.before,b=reverse?p.before:p.after;if(body.split(a).length-1!==p.count)throw Error("Wrong patch cardinality "+p.label);body=body.split(a).join(b);}return body;}
 for(const[label,current,changes]of[["raw",raw,inv.proof_only_draft_changes.filter(x=>x.label==="guard-dsimp-terminal")],["actual",actual,inv.proof_only_draft_changes.filter(x=>x.label!=="guard-dsimp-terminal")]]){
  const before=inv.preserved_drafts.find(d=>d.label===label);c(label+" original draft identity",eq(H.ident(before.body),before.identity));
  c(label+" exact draft forward",patch(before.body,changes)===current);
  c(label+" exact draft inverse",patch(current,changes,true)===before.body);
  const old=scan(before.body).filter(d=>!d.private),now=scan(current).filter(d=>!d.private);
  c(label+" same public headers/types",old.length===now.length&&old.every((d,i)=>d.header===now[i].header&&d.type===now[i].type));
  c(label+" same predicate bodies",old.filter(d=>d.kind==="def").every(d=>d.body===get(now,d.name).body));
 }
 return{schema:"p196.u1-three-return.source-data-checks.v1",method:"Pure JavaScript source/API/body/inverse comparisons; no Lean elaboration, solver, enumeration or native action",checks,total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),inventories,field_joins:joins,scope:{host:0,native:0,provider_proof:0,fixture_search:0,enumeration:0,ref:0,budget:0}};
};
