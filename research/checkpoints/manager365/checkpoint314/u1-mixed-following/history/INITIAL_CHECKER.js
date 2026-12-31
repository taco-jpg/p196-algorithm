"use strict";
const P=Function(" function mask(s){\n  let out=s.split(\"\"),b=0,line=false,str=false;\n  for(let i=0;i<s.length;i++){\n   if(line){if(s[i]===\"\\n\")line=false;else out[i]=\" \";continue;}\n   if(b){if(s.slice(i,i+2)===\"/-\"){out[i]=out[i+1]=\" \";b++;i++;}else if(s.slice(i,i+2)===\"-/\"){out[i]=out[i+1]=\" \";b--;i++;}else if(s[i]!==\"\\n\")out[i]=\" \";continue;}\n   if(str){if(s[i]===\"\\\\\"&&i+1<s.length){out[i]=out[i+1]=\" \";i++;}else if(s[i]==='\"'){out[i]=\" \";str=false;}else if(s[i]!==\"\\n\")out[i]=\" \";continue;}\n   if(s.slice(i,i+2)===\"--\"){out[i]=out[i+1]=\" \";line=true;i++;}\n   else if(s.slice(i,i+2)===\"/-\"){out[i]=out[i+1]=\" \";b=1;i++;}\n   else if(s[i]==='\"'){out[i]=\" \";str=true;}\n  }\n  if(b||str)throw Error(\"Unterminated bounded lexical input\");return out.join(\"\");\n }\n function top(s,needle,start=0){\n  let depth=0;const z=mask(s);\n  for(let i=start;i<z.length;i++){if(depth===0&&z.startsWith(needle,i))return i;\n   if(\"([{\".includes(z[i]))depth++;else if(\")]}\".includes(z[i]))depth--;\n   if(depth<0)throw Error(\"Unbalanced top-level input\");\n  }return -1;\n }\n function args(b){\n  const z=mask(b),a=[];let i=0;\n  while(i<z.length){if(/\\s/.test(z[i])){i++;continue;}\n   if(!\"({[\".includes(z[i]))throw Error(\"Unexpected binder: \"+z.slice(i,i+25));\n   let start=i,depth=0;do{if(\"({[\".includes(z[i]))depth++;else if(\")}]\".includes(z[i]))depth--;i++;if(i>z.length)throw Error(\"Unclosed binder\");}while(depth);\n   const group=z.slice(start+1,i-1),colon=top(group,\":\");\n   if(colon<0)throw Error(\"Unnamed bounded binder \"+group);\n   a.push(...group.slice(0,colon).trim().split(/\\s+/).filter(Boolean));\n  }return a;\n }\n function scan(s){\n  const z=mask(s),ns=/^namespace ([^\\s]+)$/m.exec(z)?.[1];\n  if(!ns)throw Error(\"No owner namespace\");\n  const marks=[...z.matchAll(/^(?:(private) )?(def|theorem) ([A-Za-z_][A-Za-z_0-9']*)/gm)];\n  return marks.map((d,i)=>{\n   const start=d.index,next=i+1<marks.length?marks[i+1].index:z.length;\n   const stop=/^(?:#print axioms |end(?: |$))/m.exec(z.slice(start,next));\n   const end=stop?start+stop.index:next,chunk=s.slice(start,end).trim(),pos=top(chunk,\":=\");\n   if(pos<0)throw Error(\"Missing declaration assignment \"+d[3]);\n   const header=chunk.slice(0,pos).trim(),intro=/^(?:private )?(?:def|theorem) [A-Za-z_][A-Za-z_0-9']*/.exec(header)[0];\n   const rest=header.slice(intro.length),colon=top(rest,\":\");\n   if(colon<0)throw Error(\"Missing return type \"+d[3]);\n   const binders=rest.slice(0,colon).trim(),type=rest.slice(colon+1).trim(),as=args(binders);\n   return {name:d[3],kind:d[2],private:!!d[1],qualified:ns+\".\"+d[3],namespace:ns,header,binders,args:as,arity:as.length,type,body:chunk.slice(pos+2).trim(),declaration:chunk};\n  });\n }\n\nreturn {mask,top,args,scan};")();

return function run(records,H){
 const checks=[],c=(name,pass)=>checks.push({name,pass:!!pass}),norm=s=>P.mask(s).replace(/\s+/g," ").trim(),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const M=new Map(records.map(r=>[r.path,r])),B=p=>{if(!M.has(p))throw Error("Missing "+p);return M.get(p).body;};
 const clean=d=>{const e=P.mask(d.declaration).trimEnd().length,declaration=d.declaration.slice(0,e).trimEnd();return {...d,declaration,body:declaration.slice(P.top(declaration,":=")+2).trim()};};
 const scan=s=>P.scan(s).map(clean),get=(ds,n)=>{const d=ds.find(x=>x.name===n);if(!d)throw Error("Missing declaration "+n);return d;};
 for(const r of records)c("whole input identity "+r.path,eq(H.ident(r.body),r.identity));
 const raw=B("sources/P196/Direct196Nongrowth/TwoEntryTenOneMixedReturnCore.lean"),actual=B("sources/P196/Direct196Nongrowth/TwoEntryActualTenOneMixedReturn.lean");
 const parent=B("references/PARENT_ACTUAL.lean"),parentAudit=B("references/PARENT_FULL_201_1500.lean"),donor=B("references/PRIVATE_HELPER_DONOR.lean");
 const rd=scan(raw),ad=scan(actual),pd=scan(parent),dd=scan(donor),pub=[...rd.filter(d=>!d.private),...ad];
 const api=JSON.parse(B("FULL_API.json")),inv=JSON.parse(B("EXACT_ADDITIVE_INVERSE.json"));
 c("selected raw",H.ident(raw).git_blob==="03f040df1cae2d69c3e3651199611d8b32353c48");
 c("selected Actual",H.ident(actual).git_blob==="cf4e780339969309fe20ddbe4644bbba28a2f199");
 c("selected parent",H.ident(parent).git_blob==="752056228876c5b52ebdfb233f180fbf321734f8");
 const imports=s=>[...s.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]);
 c("raw sole import",eq(imports(raw),["P196.Direct196Nongrowth.TwoEntryFirstCarryReturnCore"]));
 c("Actual exact imports",eq(imports(actual),["P196.Direct196Nongrowth.TwoEntryTenOneMixedReturnCore","P196.Direct196Nongrowth.TwoEntryActualTenOneThreeReturn"]));
 c("public12/93/8",pub.length===12&&pub.reduce((n,d)=>n+d.arity,0)===93&&pub.filter(d=>d.kind==="def").length===8);
 for(const [label,s,ds]of[["raw",raw,rd],["Actual",actual,ad]]){
  const lex=P.mask(s);
  c(label+" strict source options",lex.includes("set_option autoImplicit false")&&lex.includes("set_option Elab.async false"));
  c(label+" no proof escape",!/\b(?:sorry|admit|unsafe|native_decide)\b|^\s*axiom\s/m.test(lex));
  c(label+" no named opaque decide",!/\bdecide\b/.test(lex));
  c(label+" no ground rw/decide tail",!/\brw[^\n]*\n\s*(?:decide|exact\s+of_decide_eq_true)\b/.test(lex));
  c(label+" no reserved local/public labels",!/\b(?:have|let)\s+(?:prefix|next)\s*:|\((?:prefix|next)\s*:/.test(lex));
  for(const d of ds){
   const ids=P.mask(d.binders+"\n"+d.type+"\n"+d.body).match(/[A-Za-z_][A-Za-z0-9_']*/g)||[];
   c(label+" parameter-use "+d.name,d.args.every(a=>a.startsWith("_")||ids.filter(x=>x===a).length>=2||(d.name==="mixed_exit_return_from_retained"&&a==="ql5"&&d.body.includes("have qforward : carry q 6 = (q 5 + carry q 5) / 10 := rfl")&&d.body.includes("have ql6 : carry q 6 = 0 := by omega"))));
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
 const ba=x=>{const s=norm(x.proof);return s==="exact Iff.rfl"||s==="exact rfl"||s.startsWith("function Object() { [native code] } ")||/^funext\b[\s\S]*rfl$/.test(s);};
 const publicText=B("audits/FULL_PUBLIC_12_93.lean"),fullText=B("audits/FULL_PUBLIC_IMPORTED_213_1593.lean");
 const parts={public:audits(publicText),parent:audits(parentAudit),full:audits(fullText)},inventories={};
 for(const[name,xs]of Object.entries(parts))inventories[name]={declarations:xs.length,arguments:xs.reduce((n,x)=>n+x.args.length,0),bodies:xs.filter(ba).length};
 for(const[name,d,a,b]of[["public",12,93,8],["parent",201,1500,109],["full",213,1593,117]])c(name+" complete counts",eq(inventories[name],{declarations:d,arguments:a,bodies:b}));
 for(let i=0;i<pub.length;i++){
  const d=pub[i],x=parts.public[i],type=d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔ ("+d.body+")":d.type;
  c("audit complete binders "+d.name,norm(x.binders)===norm(d.binders)&&eq(x.args,d.args));
  c("audit full type/body "+d.name,norm(x.type)===norm(type));
  c("audit direct proof "+d.name,norm(x.proof)===(d.kind==="def"?"exact Iff.rfl":"exact "+d.qualified+" "+d.args.join(" ")));
  c("audit exact axiom query "+d.name,x.query===d.qualified);
 }
 c("inherited201 assertions exact",eq(parts.full.slice(0,201),parts.parent));
 c("new12 assertions exact",eq(parts.full.slice(201),parts.public));
 c("whole inherited audit bytes retained",fullText.includes(parentAudit));
 c("213 unique queries",new Set(parts.full.map(x=>x.query)).size===213);
 const ownerDecls=["references/UNIFORM_OWNER.lean","references/COUPLED_OWNER.lean","references/GROWING_OWNER.lean","references/FIRST_RETURN_OWNER.lean"].flatMap(p=>scan(B(p)));
 for(const name of["NineBandAt","NineLowExit","SameCoupledContext","SameGrowingCoupledContext","FirstGReturn","GuardedRColumn","GuardedAlphabet"]){
  const d=get(ownerDecls,name),a=parts.full.find(x=>x.query===d.qualified),body=name==="GuardedRColumn"?d.body.replace("let R := nextColumns g P\n","let R := nextColumns g P;\n"):d.body;
  c("imported complete predicate "+name,!!a&&norm(a.type)===norm(d.qualified+" "+d.args.join(" ")+" ↔ ("+body+")"));
 }
 const guardOwner=get(ownerDecls,"guarded_r_column"),guardAudit=parts.full.find(x=>x.query===guardOwner.qualified);
 c("full existing guard call type",norm(guardAudit.binders)===norm(guardOwner.binders)&&norm(guardAudit.type)===norm(guardOwner.type));
 function flat(s){
  s=s.trim();if(P.mask(s).trimStart().startsWith("∃")){const comma=P.top(s,",");return P.mask(s.slice(0,comma)).replace(/^\s*∃/,"").trim().split(/\s+/).map(name=>({kind:"witness",name})).concat(flat(s.slice(comma+1)));}
  const and=P.top(s,"∧");return and<0?[{kind:"field",type:s}]:[{kind:"field",type:s.slice(0,and).trim()},...flat(s.slice(and+1))];
 }
 const main=get(rd,"mixed_low_following_return"),supply=get(ad,"mixed_exit_return_from_retained"),enrich=get(ad,"enrich_same_one_mixed"),root=get(ad,"retain_same_one_mixed");
 const joins=[];
 for(const[oldName,newName,d,copy,extra]of[["TenOneThreeAt","TenOneMixedAt",enrich,"retained","mixed"],["ActualTenOneThreeHistory","ActualTenOneMixedHistory",root,"parent","enrich"]]){
  const old=get(pd,oldName),fresh=get(ad,newName),fields=flat(old.body),pat=/rcases (?:history|selected) with\s*⟨([\s\S]*?)⟩/.exec(d.body)[1].split(",").map(x=>x.trim()),tuple=/exact ⟨([\s\S]*?)⟩\s*$/.exec(d.body)[1].split(",").map(x=>x.trim());
  c(oldName+" first whole old predicate",fresh.body.startsWith(oldName+" "+old.args.join(" ")+" ∧"));
  c(oldName+" whole literal old body",fresh.body.includes(old.body));
  c(oldName+" exact full destructure",pat.length===fields.length);
  c(oldName+" exact same reconstruction",eq(tuple,[copy,...pat,extra]));
  for(let i=0;i<fields.length;i++)if(fields[i].kind==="witness")c(oldName+" same witness "+fields[i].name,pat[i]===fields[i].name);
  joins.push({parent:oldName,new_predicate:newName,destructured:pat.length,reconstructed:tuple.length,fields:fields.map((f,i)=>({binder:pat[i],...f}))});
 }
 c("original9 exact full binder list",root.binders===get(pd,"retain_same_one_three").binders&&root.arity===9&&api.original_nine===root.binders);
 c("one complete parent call",root.body.split("retain_same_one_three t P d p g ht old fourth start").length===2);
 c("same actual coupled witness supplied",root.body.includes("enrich_same_one_mixed t W P w d p g coupled (oneEnrich q10)"));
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
 ["retained mixed state first",main.type.startsWith("MixedLowExitState W P q h p g i ∧")],
 ["true mixed inlet correlation",get(rd,"MixedLowExitState").body.includes("g i = 2 * carry h (P - (i + 1)) + carry p (P - (i + 1))")],
 ["mixed initial selector retained",get(rd,"MixedLowExitState").body.includes("(g i = 1 ∨ g i = 2)")],
 ["actual carry correlation alias",main.body.includes("have correlatedJ : g i = 2 * carry h (P - j) + carry p (P - j) := correlated")],
 ["guarded ground dsimp",main.body.includes("have previous : j - 1 = i := by dsimp [j] <;> omega")],
 ["true growing q map",main.body.includes("rw [qh j (by omega), previous, qi7, qlj, qback] at eqQ")],
 ["complete SAME physical context",main.body.includes("rcases ctx.2.2.2.2 with ⟨ah, ap, ag, hend, pend, gend, hp, pg, guard⟩")],
 ["physical coefficient bounds",main.body.includes("have qcap : q j ≤ 18")&&main.body.includes("have pcap : p j ≤ 18")&&main.body.includes("have gcap : g j ≤ 18")],
 ["all true reflected equations retained",main.body.includes("actual_back P h j ah")&&main.body.includes("actual_back P p j ap")&&main.body.includes("actual_back P g j ag")],
 ["h interval from same q map",main.body.includes("have hmin : 7 ≤ h j")&&main.body.includes("have hcap : h j ≤ 17")],
 ["q-choice true quotient join",main.body.includes("have qChoice (x : Nat) (fixed : h j = x + 7) (hx : x ≤ 8)")&&main.body.includes("have back : carry q (W - j) = 0")&&main.body.includes("have back : carry q (W - j) = 1")],
 ["qzero impossible high arm removed",main.body.includes("have qZero (fixed : h j = 7)")&&main.body.includes("rcases high with ⟨q9, out, _back⟩")],
 ["full guard reused",main.body.includes("guarded_r_column P g j ag gend guard (by omega)")],
 ["existing alphabet reused",main.body.includes("have alphabet := rcolumn.2.2.2.2.2.2.2.2")],
 ["same high-return growing balance",main.body.includes("nextColumns g P j + 10 = g j + g i + 1")],
 ["g1 lower and upper proof split",main.body.includes("by_cases hnine : h j = 9")&&main.body.includes("have gmin : 11 ≤ g j")],
 ["g1 zero alternative full ports",main.body.includes("g j = 0 ∧ h j = 9 ∧ p j = 9 ∧ FollowingQChoice W q j 2 11")],
 ["g1 high alternatives exact",get(rd,"MixedOneHighColumns").body.includes("(g j = 11 ∨ g j = 12)")&&get(rd,"MixedOneHighColumns").body.includes("(g j = 17 ∨ g j = 18)")],
 ["g1 high true phase",get(rd,"MixedOneHighColumns").body.startsWith("carry h (j + 1) = 0 ∧ carry p (j + 1) = 1 ∧")],
 ["g1 q zero and q1/10 joined",get(rd,"MixedOneHighColumns").body.includes("q j = 0 ∧ carry q (j + 1) = 0 ∧ carry q (W - j) = 0")&&get(rd,"MixedOneHighColumns").body.includes("FollowingQChoice W q j 1 10")],
 ["g2 p9 exception preserved",main.body.includes("have p9g9 (p9 : p j = 9) : g j = 9")],
 ["g2 high/low guard split",main.body.includes("by_cases high : 10 ≤ g j")&&main.body.includes("have gu : g j ≤ 8")],
 ["g2 high phase exact",get(rd,"MixedTwoHighColumns").body.startsWith("carry h (j + 1) = 1 ∧ carry p (j + 1) = 0 ∧")],
 ["g2 q choices exact",["FollowingQChoice W q j 4 13","FollowingQChoice W q j 5 14","FollowingQChoice W q j 6 15"].every(x=>get(rd,"MixedTwoHighColumns").body.includes(x))],
 ["q alternates retain correlated carries",get(rd,"FollowingQChoice").body.includes("q j = low ∧ carry q (j + 1) = 0 ∧ carry q (W - j) = 0")&&get(rd,"FollowingQChoice").body.includes("q j = high ∧ carry q (j + 1) = 1 ∧ carry q (W - j) = 1")],
 ["same return iff threshold",main.body.includes("have iffReturn : returnIndex = j ↔ 10 ≤ g j")],
 ["same return original firstness",main.body.includes("first.2.2.2.2.2 j (by dsimp [j] <;> omega) later")],
 ["g1 delayed iff zero",get(rd,"MixedLowFollowingData").body.includes("g i = 1 → (returnIndex ≠ j ↔ g j = 0)")],
 ["g2 delayed five alternatives",get(rd,"MixedLowFollowingData").body.includes("g j = 1 ∨ g j = 2 ∨ g j = 7 ∨ g j = 8 ∨ g j = 9")],
 ["actual same selected q7/g1or2",supply.body.includes("rcases selected with ⟨q7, g12⟩")],
 ["actual inherited seven-arm correlation",supply.body.includes("g 5 = 2 * carry h (P - 6) + carry p (P - 6)")],
 ["actual full low exit supplied",supply.body.includes("small.2.2.2.2.2 (by omega : g 5 ≤ 4)")],
 ["actual true q reflected update",supply.body.includes("(folded_carry_transition q W 5 (by omega) aq.2.2.2.1).2")],
 ["uniform theorem same actual call",supply.body.includes("mixed_low_following_return W P q h p g 5 ctx room state")],
 ["all original supplied exit and run fields",supply.body.includes("continued.2 k returnIndex hk exitAt before first")],
 ["same first exit5 join",supply.body.includes("supplied.1 u1 (Or.inl q7)")],
 ["same return data full projection",supply.body.includes("followingResult.2.2.2.2.2 returnIndex atFive.2")],
 ["full PostReturn only index rewrite",supply.body.includes("simpa only [atFive.1] using supplied.2.2")],
 ["room from SAME a",enrich.body.includes("have sameMU : M = U := ports.1")&&enrich.body.includes("have sameLM : L + 1 = M := ports.2.2.2.1")&&enrich.body.includes("have room : 6 < W := by omega")],
 ["u1 derived internally",enrich.body.includes("rcases (small q17).1 with first | second")&&enrich.body.includes("have qSeven := selected.1")],
 ["no new return choice",!/Classical\.choose|choose\s+returnIndex|obtain\s+⟨returnIndex/.test(actual+raw)],
 ["no physical occurrence claim",api.status==="SOURCE_ONLY_UNCOMPILED"]
 ];for(const[n,p]of obligations)c(n,p);
 for(const cp of api.private_helper_copies)c("literal private helper "+cp.selected.name,get(rd,cp.selected.name).declaration===get(dd,cp.selected.name).declaration&&cp.selected.declaration===cp.donor.declaration);
 c("two additive new files",inv.new_files.length===2);
 for(const f of inv.new_files)c("exact new file overlay "+f.path,B(f.path)===f.body&&eq(H.ident(f.body),f.identity)&&f.inverse==="REMOVE_ONLY_THIS_ADDED_MEMBER");
 c("literal inverse old At",inv.parent_constructions.old_at===get(pd,"TenOneThreeAt").declaration);
 c("literal inverse old history",inv.parent_constructions.old_history===get(pd,"ActualTenOneThreeHistory").declaration);
 function patch(body,changes,reverse=false){for(const p of(reverse?[...changes].reverse():changes)){const a=reverse?p.after:p.before,b=reverse?p.before:p.after;if(body.split(a).length-1!==p.count)throw Error("Wrong patch cardinality "+p.label);body=body.split(a).join(b);}return body;}
 const wd=inv.wrapper_derivation;
 for(const[label,old,now,changes]of[["enrich",wd.parent_enrich,wd.selected_enrich,wd.changes.enrich],["endpoint",wd.parent_endpoint,wd.selected_endpoint,wd.changes.endpoint]]){
  c(label+" literal selected proof",now===get(ad,label==="enrich"?"enrich_same_one_mixed":"retain_same_one_mixed").declaration);
  c(label+" literal parent donor",old===get(pd,label==="enrich"?"enrich_same_one_three":"retain_same_one_three").declaration);
  c(label+" exact forward",patch(old,changes)===now);
  c(label+" exact inverse",patch(now,changes,true)===old);
 }
 for(const change of inv.audit_namespace_changes){
  const current=records.find(r=>r.identity.git_blob===change.after.git_blob);
  c("selected corrected audit "+change.after.git_blob,!!current);
  const spans=change.spans.map(s=>({...s,count:1,label:"namespace-open"}));
  const prior=patch(current.body,spans,true);
  c("audit exact old identity "+change.before.git_blob,eq(H.ident(prior),change.before));
  c("audit exact reconstructed selected "+change.after.git_blob,patch(prior,spans)===current.body);
 }
 for(const[label,s]of[["public",publicText],["full",fullText]])for(const[ns,firstName]of[["Direct196Nongrowth.TwoEntryTenOneMixedReturnCore","MixedLowExitState"],["Direct196Nongrowth.TwoEntryActualTenOneMixedReturn","MixedExitReturnData"]]){
  const at=s.indexOf(ns+"."+firstName),open=s.lastIndexOf("open "+ns+"\n",at);
  c(label+" own namespace before first contract "+ns,at>=0&&open>=0&&open<at);
 }
 c("new raw checkpoint immutable",eq(H.ident(raw),inv.original_raw_checkpoint));
 c("new Actual checkpoint immutable",eq(H.ident(actual),inv.original_actual_checkpoint));
 return{schema:"p196.u1-mixed-return.source-data-checks.v1",method:"Pure JavaScript source/API/body/inverse comparisons; no Lean elaboration, solver, enumeration or native action",checks,total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),inventories,field_joins:joins,scope:{host:0,native:0,provider_proof:0,fixture_search:0,enumeration:0,ref:0,budget:0}};
};
