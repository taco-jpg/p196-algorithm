"use strict";
const P=Function(" function mask(s){\n  let out=s.split(\"\"),b=0,line=false,str=false;\n  for(let i=0;i<s.length;i++){\n   if(line){if(s[i]===\"\\n\")line=false;else out[i]=\" \";continue;}\n   if(b){if(s.slice(i,i+2)===\"/-\"){out[i]=out[i+1]=\" \";b++;i++;}else if(s.slice(i,i+2)===\"-/\"){out[i]=out[i+1]=\" \";b--;i++;}else if(s[i]!==\"\\n\")out[i]=\" \";continue;}\n   if(str){if(s[i]===\"\\\\\"&&i+1<s.length){out[i]=out[i+1]=\" \";i++;}else if(s[i]==='\"'){out[i]=\" \";str=false;}else if(s[i]!==\"\\n\")out[i]=\" \";continue;}\n   if(s.slice(i,i+2)===\"--\"){out[i]=out[i+1]=\" \";line=true;i++;}\n   else if(s.slice(i,i+2)===\"/-\"){out[i]=out[i+1]=\" \";b=1;i++;}\n   else if(s[i]==='\"'){out[i]=\" \";str=true;}\n  }\n  if(b||str)throw Error(\"Unterminated bounded lexical input\");return out.join(\"\");\n }\n function top(s,needle,start=0){\n  let depth=0;const z=mask(s);\n  for(let i=start;i<z.length;i++){if(depth===0&&z.startsWith(needle,i))return i;\n   if(\"([{\".includes(z[i]))depth++;else if(\")]}\".includes(z[i]))depth--;\n   if(depth<0)throw Error(\"Unbalanced top-level input\");\n  }return -1;\n }\n function args(b){\n  const z=mask(b),a=[];let i=0;\n  while(i<z.length){if(/\\s/.test(z[i])){i++;continue;}\n   if(!\"({[\".includes(z[i]))throw Error(\"Unexpected binder: \"+z.slice(i,i+25));\n   let start=i,depth=0;do{if(\"({[\".includes(z[i]))depth++;else if(\")}]\".includes(z[i]))depth--;i++;if(i>z.length)throw Error(\"Unclosed binder\");}while(depth);\n   const group=z.slice(start+1,i-1),colon=top(group,\":\");\n   if(colon<0)throw Error(\"Unnamed bounded binder \"+group);\n   a.push(...group.slice(0,colon).trim().split(/\\s+/).filter(Boolean));\n  }return a;\n }\n function scan(s){\n  const z=mask(s),ns=/^namespace ([^\\s]+)$/m.exec(z)?.[1];\n  if(!ns)throw Error(\"No owner namespace\");\n  const marks=[...z.matchAll(/^(?:(private) )?(def|theorem) ([A-Za-z_][A-Za-z_0-9']*)/gm)];\n  return marks.map((d,i)=>{\n   const start=d.index,next=i+1<marks.length?marks[i+1].index:z.length;\n   const stop=/^(?:#print axioms |end(?: |$))/m.exec(z.slice(start,next));\n   const end=stop?start+stop.index:next,chunk=s.slice(start,end).trim(),pos=top(chunk,\":=\");\n   if(pos<0)throw Error(\"Missing declaration assignment \"+d[3]);\n   const header=chunk.slice(0,pos).trim(),intro=/^(?:private )?(?:def|theorem) [A-Za-z_][A-Za-z_0-9']*/.exec(header)[0];\n   const rest=header.slice(intro.length),colon=top(rest,\":\");\n   if(colon<0)throw Error(\"Missing return type \"+d[3]);\n   const binders=rest.slice(0,colon).trim(),type=rest.slice(colon+1).trim(),as=args(binders);\n   return {name:d[3],kind:d[2],private:!!d[1],qualified:ns+\".\"+d[3],namespace:ns,header,binders,args:as,arity:as.length,type,body:chunk.slice(pos+2).trim(),declaration:chunk};\n  });\n }\n\nreturn {mask,top,args,scan};")();
const run=function review(records,H,P) {
 const map=new Map(records.map(r=>[r.path,r])),checks=[];
 const B=p=>{if(!map.has(p))throw Error("Missing input "+p);return map.get(p).body;};
 const c=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const norm=s=>P.mask(s).replace(/\s+/g," ").trim().replace(/\s*([()[\]{}])\s*/g,"$1");
 const clean=d=>{const end=P.mask(d.declaration).trimEnd().length;const declaration=d.declaration.slice(0,end).trimEnd();return {...d,declaration,body:declaration.slice(P.top(declaration,":=")+2).trim()};};
 const scan=s=>P.scan(s).map(clean),get=(ds,n)=>{const d=ds.find(x=>x.name===n);if(!d)throw Error("Missing declaration "+n);return d;};
 for(const r of records)c("input identity "+r.path,eq(H.ident(r.body),r.identity));
 const author=JSON.parse(B("author/COMPLETE.json")),receipt=JSON.parse(B("author/RECEIPT.json"));
 c("complete receipt exact",eq(H.ident(B("author/COMPLETE.json")),receipt.complete));
 c("author 19 literal members",author.records.length===19&&author.record_count===19&&receipt.member_count===19);
 for(const r of author.records)c("member identity "+r.path,eq(H.ident(r.body),r.identity));
 const m=new Map(author.records.map(r=>[r.path,r])),A=p=>{if(!m.has(p))throw Error("Missing member "+p);return m.get(p).body;};
 const raw=A("sources/P196/Direct196Nongrowth/TwoEntryTenOneExitReturnCore.lean"),actual=A("sources/P196/Direct196Nongrowth/TwoEntryActualTenOneExit.lean");
 const parent=A("references/TwoEntryActualTenAcceptedPrefix.lean"),donor=A("references/TwoEntryTenContinuationTransportCore.lean"),first=A("references/TwoEntryFirstCarryReturnCore.lean"),baseAudit=B("references/PARENT_FULL_182_1345.lean");
 const api=JSON.parse(A("FULL_API.json")),inv=JSON.parse(A("EXACT_ADDITIVE_INVERSE.json")),premises=JSON.parse(A("SAME_WITNESS_PREMISE_MAP.json")),dep=JSON.parse(A("DEPENDENCY_DELTA.json"));
 const rd=scan(raw),ad=scan(actual),pd=scan(parent),dd=scan(donor),fd=scan(first),pub=[...rd.filter(d=>!d.private),...ad.filter(d=>!d.private)];
 const imports=s=>[...s.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]);
 c("selected raw source",H.ident(raw).git_blob==="58012d0bb5f1e7312ae8f4971d56b58965ef39c6");
 c("selected Actual source",H.ident(actual).git_blob==="36f2090a61706c0bab160016f36f9692f03c8463");
 c("selected parent source",H.ident(parent).git_blob==="052c8ddc668a9a402ea35d9222d69eb742f7504b");
 c("selected FirstReturn owner",H.ident(first).git_blob==="2120ab3ff89eed3f924de1e4ed9ab5a4cc34a021");
 c("public inventory 9/74/5",pub.length===9&&pub.reduce((s,d)=>s+d.arity,0)===74&&pub.filter(d=>d.kind==="def").length===5);
 c("raw exact one import",eq(imports(raw),["P196.Direct196Nongrowth.TwoEntryFirstCarryReturnCore"]));
 c("Actual exact two imports",eq(imports(actual),["P196.Direct196Nongrowth.TwoEntryTenOneExitReturnCore","P196.Direct196Nongrowth.TwoEntryActualTenAcceptedPrefix"]));
 for(const [label,text,ds]of [["raw",raw,rd],["Actual",actual,ad]]){
  const lex=P.mask(text);
  c(label+" strict options",lex.includes("set_option autoImplicit false")&&lex.includes("set_option Elab.async false"));
  c(label+" no proof escapes",!/\b(?:sorry|admit|unsafe|native_decide)\b|^\s*axiom\s/m.test(lex));
  c(label+" no reserved declaration binder",!/\b(?:have|let)\s+(?:prefix|next)\s*:|\((?:prefix|next)\s*:/.test(lex));
  for(const d of ds){const ids=P.mask(d.binders+"\n"+d.type+"\n"+d.body).match(/[A-Za-z_][A-Za-z0-9_']*/g)||[];c(label+" parameter-use screening "+d.name,d.args.every(a=>a.startsWith("_")||ids.filter(x=>x===a).length>=2||(d.name==="one_exit_return_from_retained"&&a==="ql5"&&d.body.includes("have qforward : carry q 6 = (q 5 + carry q 5) / 10 := rfl")&&d.body.includes("have ql6 : carry q 6 = 0 := by omega"))));}
 }
 c("Actual wordPrefix opening",actual.includes("open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection"));
 c("API ordered public declarations",eq(pub.map(d=>d.qualified),api.public.map(d=>d.qualified)));
 for(let i=0;i<pub.length;i++){const d=pub[i],a=api.public[i];c("API header "+d.name,norm(d.header)===norm(a.header)&&eq(d.args,a.args)&&d.arity===a.arity);c("API result "+d.name,norm(d.type)===norm(a.type));c("API body "+d.name,norm(d.body)===norm(a.body));}
 const imported=[get(fd,"guarded_r_column")];
 c("imported exact 1/7",api.additional_imported.length===1&&imported[0].arity===7);
 c("imported full API",norm(imported[0].header)===norm(api.additional_imported[0].header)&&norm(imported[0].body)===norm(api.additional_imported[0].body));
 function audits(s){
  const out=[],queries=[...s.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(m=>m[1]);
  for(const m of s.matchAll(/^example\b/gm)){
   const rest=s.slice(m.index+7),end=/^(?:example\b|#print\b|open\b|set_option\b|namespace\b|end\b|import\b)/m.exec(rest),block=rest.slice(0,end?end.index:rest.length).trim();
   const markers=[...block.matchAll(/:=\s*by\b/g)],marker=markers[markers.length-1];if(!marker)throw Error("Missing audit proof boundary");
   const head=block.slice(0,marker.index).trim(),colon=P.top(head,":");
   const binders=head.slice(0,colon).trim(),type=head.slice(colon+1).trim(),proof=block.slice(marker.index+marker[0].length).trim();out.push({binders,args:P.args(binders),type,proof,query:queries[out.length]});
  }if(out.length!==queries.length)throw Error("Audit query cardinality mismatch");return out;
 }
 const bodyAudit=a=>{const p=norm(a.proof);return p==="exact Iff.rfl"||p==="exact rfl"||p.startsWith("constructor ")||/^funext\b[\s\S]*rfl$/.test(p);};
 const publicAudit=A("audits/FULL_PUBLIC_9_74.lean"),usedAudit=A("audits/ADDITIONAL_IMPORTED_1_7.lean"),fullAudit=A("audits/FULL_PUBLIC_IMPORTED_192_1426.lean");
 const parts={public:audits(publicAudit),additional:audits(usedAudit),parent:audits(baseAudit),full:audits(fullAudit)},inventories={};
 for(const [name,xs]of Object.entries(parts))inventories[name]={declarations:xs.length,arguments:xs.reduce((s,x)=>s+x.args.length,0),body:xs.filter(bodyAudit).length};
 for(const [name,n,a,b]of [["public",9,74,5],["additional",1,7,0],["parent",182,1345,99],["full",192,1426,104]])c(name+" complete audit inventory",eq(inventories[name],{declarations:n,arguments:a,body:b}));
 for(const [label,ds,xs]of [["public",pub,parts.public],["additional",imported,parts.additional]])for(let i=0;i<ds.length;i++){
  const d=ds[i],x=xs[i],type=d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔ ("+d.body+")":d.type;
  c(label+" full binders "+d.name,norm(x.binders)===norm(d.binders)&&eq(x.args,d.args));
  c(label+" full type/body "+d.name,norm(x.type)===norm(type));
  c(label+" exact call "+d.name,norm(x.proof)===(d.kind==="def"?"exact Iff.rfl":"exact "+d.qualified+" "+d.args.join(" ")));
  c(label+" exact query "+d.name,x.query===d.qualified);
 }
 c("literal parent assertions",eq(parts.full.slice(0,182),parts.parent));c("literal new assertions",eq(parts.full.slice(182,191),parts.public));c("literal additional assertion",eq(parts.full.slice(191),parts.additional));
 const withoutImports=s=>s.replace(/^import[^\n]+\n/gm,"").trim();
 c("whole nonimport parent literal prefix",withoutImports(fullAudit).startsWith(withoutImports(baseAudit)));
 c("unique 192 queries",new Set(parts.full.map(x=>x.query)).size===192);
 c("following predicate let separator",get(rd,"LowExitFollowingNine").body.startsWith("let j := i + 1;\n"));
 const ownerDecls=[scan(B("references/UNIFORM_OWNER.lean")),scan(B("references/COUPLED_OWNER.lean")),scan(B("references/GROWING_OWNER.lean")),fd].flat();
 for(const name of ["NineBandAt","NineLowExit","SameCoupledContext","SameGrowingCoupledContext","FirstGReturn","GuardedRColumn"]){
  const d=get(ownerDecls,name),a=parts.full.find(x=>x.query===d.qualified);const body=name==="GuardedRColumn"?d.body.replace("let R := nextColumns g P\n","let R := nextColumns g P;\n"):d.body;c("imported owner full body "+name,!!a&&norm(a.type)===norm(d.qualified+" "+d.args.join(" ")+" ↔ ("+body+")"));
 }
 function flat(s){s=s.trim();if(P.mask(s).trimStart().startsWith("∃")){const comma=P.top(s,",");return P.mask(s.slice(0,comma)).replace(/^\s*∃/,"").trim().split(/\s+/).map(name=>({kind:"witness",name})).concat(flat(s.slice(comma+1)));}const and=P.top(s,"∧");return and<0?[{kind:"field",type:s}]:[{kind:"field",type:s.slice(0,and).trim()},...flat(s.slice(and+1))];}
 const lf=flat(get(ownerDecls,"NineLowExit").body),ff=flat(get(fd,"FirstGReturn").body),gf=flat(get(fd,"GuardedRColumn").body.split("\n").slice(1).join("\n"));
 c("low g carry projection",norm(lf[3].type)===norm("carry g (j + 1) = 0"));
 c("previous reflected g projection",norm(lf[4].type)===norm("carry g (P - j) = 0"));
 c("low R carry projection",norm(lf[6].type)===norm("carry (nextColumns g P) (j + 1) = 1"));
 c("return high coefficient projection",norm(ff[4].type)===norm("10 ≤ g r"));
 c("complete LowGuard projection",norm(gf[7].type)===norm("LowGuard (R i) (carry R i) (carry R (P - i))"));
 const main=get(rd,"zero_back_low_exit_following_nine"),supply=get(ad,"one_exit_return_from_retained"),enrich=get(ad,"enrich_same_one_exit"),root=get(ad,"retain_same_one_exit");
 const obligations=[
  ["arbitrary interior room",main.binders.includes("(room : i + 1 < W)")],
  ["retained full low-exit state",main.type.startsWith("ZeroBackLowExit W P q h p g i ∧")],
  ["true following predecessor index",main.body.includes("have previous : j - 1 = i := by dsimp [j]; omega")],
  ["complete nongrowing context",main.body.includes("rcases ctx.2.2.2.2 with ⟨ah, ap, ag, hend, pend, gend, hp, pg, guard⟩")],
  ["growing true q adjacent equation",main.body.includes("rw [qh j (by omega), previous, qlj, qback] at eqQ")],
  ["true q coefficient bound",main.body.includes("have qcap : q j ≤ 18 := aq.2.2.1 j hj")],
  ["two reflected zero inlets",main.body.includes("rw [hbj] at backH")&&main.body.includes("rw [pbj] at backP")],
  ["following h lower bound",main.body.includes("have hmin : 7 ≤ h j")],
  ["h nine genuine map",main.body.includes("rw [hp j (by omega), hlj, hbj] at eqH")],
  ["p g true carry maps",main.body.includes("rw [pg j (by omega), p9, plj, pbj, plNext, pbNext] at eqP")],
  ["following g zero phase",main.body.includes("have glj : carry g j = 0 := exited.2.2.2.1")&&main.body.includes("have glNext : carry g (j + 1) = 0")],
  ["no following NineBandAt claim",!get(rd,"LowExitFollowingNine").body.includes("NineBandAt")],
  ["full original guard used",main.body.includes("guarded_r_column P g j ag gend guard (by omega)")],
  ["fourteen actual R low one",main.body.includes("rw [fourteen, rlj] at guarded")&&main.body.includes("2 * 4 + 1 + carry (nextColumns g P) (P - j) ≤ 9")],
  ["same supplied return index",main.body.includes("have high := first.2.2.2.2.1")&&main.body.includes("rw [same, g9] at high")],
  ["selected old u1 ports",supply.body.includes("have rows := small.2.2.1 u1")],
  ["seven zero inlets derived",supply.body.includes("have hb6 : carry h (P - 6) = 0 := by omega")&&supply.body.includes("have pb6 : carry p (P - 6) = 0 := by omega")],
  ["eight exact zero inlets retained",supply.body.includes("rcases eight with ⟨_ub, _vb, _v5, q8, h16, p12, g4, hb6, pb6⟩")],
  ["true q reflected recurrence",supply.body.includes("(folded_carry_transition q W 5 (by omega) aq.2.2.2.1).2")&&supply.body.includes("have index : W - 1 - 5 = W - 6 := by omega")],
  ["existing low exit implication",supply.body.includes("have exited := small.2.2.2.2.2 glow")],
  ["same k return and complete old data",supply.body.includes("continued.2 k returnIndex hk exitAt before first")&&supply.body.includes("supplied.1 u1 qcases")],
  ["PostReturn changes only index rewrite",supply.body.includes("simpa only [atFive.1] using supplied.2.2")],
  ["bound on same supplied return",supply.body.includes("delayed returnIndex atFive.2")],
  ["room from SAME a width equalities",enrich.body.includes("have sameMU : M = U := ports.1")&&enrich.body.includes("have sameLM : L + 1 = M := ports.2.2.2.1")&&enrich.body.includes("have room : 6 < W := by omega")],
  ["pointwise ctx supplied internally",root.body.includes("enrich_same_one_exit t W P w d p g coupled (accepted q10)")],
  ["original nine literal",root.binders===get(pd,"retain_same_accepted_prefix").binders&&root.arity===9&&api.original_nine===root.binders],
  ["one original parent call",root.body.split("retain_same_accepted_prefix t P d p g ht old fourth start").length===2]
 ];for(const [name,pass]of obligations)c(name,pass);
 const fields=[];
 for(const [oldName,newName,d,copy,extra]of [["TenAcceptedPrefixAt","TenOneExitAt",enrich,"retained","one"],["ActualTenAcceptedPrefixHistory","ActualTenOneExitHistory",root,"parent","enrich"]]){
  const old=get(pd,oldName),fresh=get(ad,newName),fs=flat(old.body),pat=/rcases (?:history|selected) with\s*⟨([\s\S]*?)⟩/.exec(d.body)[1].split(",").map(x=>x.trim()),tuple=/exact ⟨([\s\S]*?)⟩\s*$/.exec(d.body)[1].split(",").map(x=>x.trim());
  c(oldName+" whole old predicate first",fresh.body.startsWith(oldName+" "+old.args.join(" ")+" ∧"));c(oldName+" literal old body",fresh.body.includes(old.body));c(oldName+" full destructure",pat.length===fs.length);c(oldName+" full reconstruction",eq(tuple,[copy,...pat,extra]));
  for(let i=0;i<fs.length;i++)if(fs[i].kind==="witness")c(oldName+" SAME "+fs[i].name,pat[i]===fs[i].name);
  fields.push({parent:oldName,destructured:pat.length,reconstructed:tuple.length,fields:fs.map((f,i)=>({binder:pat[i],...f}))});
 }
 const pc=inv.parent_constructions;
 c("inverse whole old pointwise",pc.old_at===get(pd,"TenAcceptedPrefixAt").declaration);c("inverse whole old endpoint",pc.old_history===get(pd,"ActualTenAcceptedPrefixHistory").declaration);
 c("inverse pointwise construction",get(ad,"TenOneExitAt").body.startsWith(pc.at_prefix)&&norm(get(ad,"TenOneExitAt").body).endsWith(norm("("+pc.at_tail+")")));
 c("inverse endpoint construction",get(ad,"ActualTenOneExitHistory").body.startsWith(pc.history_prefix)&&norm(get(ad,"ActualTenOneExitHistory").body).endsWith(norm("("+pc.history_tail+")")));
 c("two additive source files",inv.additions.length===2);
 for(const f of inv.additions)c("added file exact "+f.path,f.body===A(f.path)&&eq(H.ident(f.body),f.identity));
 for(const cp of inv.private_copies){const x=get(rd,cp.selected.name),y=get(dd,cp.donor.name);c("literal helper "+x.name,x.declaration===y.declaration&&norm(cp.selected.declaration)===norm(x.declaration)&&norm(cp.donor.declaration)===norm(y.declaration));c("helper donor identity "+x.name,eq(H.ident(donor),cp.donor.owner)&&eq(H.ident(raw),cp.selected.owner));}
 const draft=inv.computed_only_helper_draft;c("computed helper draft identity",eq(H.ident(draft.body),draft.identity));
 function patch(s,spans,reverse=false){for(const p of(reverse?[...spans].reverse():spans)){const a=reverse?p.after:p.before,b=reverse?p.before:p.after;if(s.split(a).length!==2)throw Error("Nonunique helper span");s=s.replace(a,b);}return s;}
 const fixed=patch(draft.body,draft.changes);c("helper exact forward",fixed.trimEnd()===supply.declaration);c("helper exact inverse",patch(fixed,draft.changes,true)===draft.body);
 c("no invented helper compiler event",inv.observed_compiler_events===0&&draft.publication==="NOT_PUBLISHED_SEPARATELY");
 c("no new original premise or index choice",premises.new_original_hypotheses.length===0&&premises.new_return_choice===false);
 c("remaining u1 alternatives retained",premises.unresolved.includes("q5=6/g5=9")&&premises.unresolved.includes("q5=7/g5=1,2,3"));
 c("exact direct import delta",dep.new_direct_edges===3&&eq(dep.nodes[0].imports,imports(raw))&&eq(dep.nodes[1].imports,imports(actual)));
 return {schema:"p196.u1-delayed-return.independent-checks.v1",method:"Pure JavaScript DATA/source/API/inverse comparisons; no Lean elaboration or execution",checks,passed:checks.filter(x=>x.pass).length,total:checks.length,failed:checks.filter(x=>!x.pass),inventories,field_joins:fields,scope:{native:0,host:0,provider_proof:0,ref:0,budget:0}};
};
return (records,H)=>run(records,H,P);
