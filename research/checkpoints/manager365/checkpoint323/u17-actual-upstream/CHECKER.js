"use strict";
function run(I,H,S,G,P){
 const checks=[];function check(name,pass,detail){checks.push({name,pass:!!pass,detail:detail===undefined?null:detail});}
 function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
 function compact(s){return s.replace(/\s+/g," ").trim();}
 function bodies(a){return a.filter(x=>x.proof==="exact Iff.rfl"||x.proof==="exact rfl"||/^funext\b/.test(x.proof)||x.query==="Direct196Nongrowth.KFourUnitFourPreviousImageCore.SameIncomingDigits").length;}
 const A=JSON.parse(I.api),V=JSON.parse(I.inverse),U=JSON.parse(I.supply),T=JSON.parse(I.topics);
 for(const [name,expected] of Object.entries(I.expected)){check("identity/"+name,same(H.ident(I[name]),expected),H.ident(I[name]));}
 const cd=S.scan(I.core),od=S.scan(I.outer),pd=S.scan(I.partial),pub=[...cd,...od].filter(d=>!d.private),priv=[...cd,...od].filter(d=>d.private);
 check("public inventory",same(pub.map(x=>[x.qualified,x.arity,x.kind]),A.public.map(x=>[x.qualified,x.arity,x.kind])));
 check("all declarations",cd.length===22&&od.length===38,{core:cd.length,outer:od.length});
 for(const d of [...pub,...priv]){
  const a=(d.private?A.private:A.public).find(x=>x.qualified===d.qualified);
  check("API header/"+d.qualified,a&&a.header===d.header);
  check("API args/"+d.qualified,a&&same(a.args,d.args)&&a.arity===d.arity);
  check("API type/"+d.qualified,a&&a.type===d.type);
  check("API body/"+d.qualified,a&&a.body===d.body);
 }
 for(const d of pd){const now=cd.find(x=>x.name===d.name);check("early declaration retained/"+d.name,now&&now.declaration===d.declaration);}
 const imports=[A.selected.core.module,A.selected.outer.module];
 const generated={core_audit:G.audit([imports[0]],cd.filter(x=>!x.private)),outer_audit:G.audit(imports,od.filter(x=>!x.private)),public_audit:G.audit(imports,pub),full_audit:imports.map(x=>"import "+x).join("\n")+"\n"+I.parent_full+"\n"+G.section(pub)};
 for(const [name,text] of Object.entries(generated))check("audit regenerated/"+name,text===I[name]);
 const parses={core:P.blocks(I.core_audit),outer:P.blocks(I.outer_audit),new:P.blocks(I.public_audit),full:P.blocks(I.full_audit),inherited:P.blocks(I.parent_full)};
 for(const [name,parsed] of Object.entries(parses)){
  const got={queries:parsed.length,arguments:parsed.reduce((n,x)=>n+x.args.length,0),bodies:bodies(parsed)};
  check("counts/"+name,same(got,A.counts[name]),got);
  check("query uniqueness/"+name,new Set(parsed.map(x=>x.query)).size===parsed.length);
 }
 for(const d of pub){
  for(const key of ["new","full"]){
   const a=parses[key].find(x=>x.query===d.qualified);
   check("audit query/"+key+"/"+d.name,!!a);
   check("audit args/"+key+"/"+d.name,a&&same(a.args,d.args));
   check("audit binder/"+key+"/"+d.name,a&&compact(a.binders)===compact(d.binders));
   const target=d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔\n    ("+d.body+")":d.type;
   check("audit full type or body/"+key+"/"+d.name,a&&compact(a.type)===compact(target));
   check("audit proof/"+key+"/"+d.name,a&&(d.kind==="def"?a.proof==="exact Iff.rfl":a.proof==="exact "+d.qualified+" "+d.args.join(" ")));
   check("audit own open/"+key+"/"+d.name,a&&a.opens.includes(d.namespace));
  }
 }
 for(let i=0;i<parses.inherited.length;i++){
  const a=parses.inherited[i],b=parses.full[i];
  check("inherited query/"+i,b&&b.query===a.query);
  check("inherited complete type/"+i,b&&b.type===a.type);
  check("inherited ordered arguments/"+i,b&&same(b.args,a.args));
  check("inherited full body-proof/"+i,b&&b.proof===a.proof);
 }
 for(const x of V.creation_files){
  const text=x.module===A.selected.core.module?I.core:I.outer;
  check("creation exact/"+x.module,x.before===""&&x.after===text&&same(x.after_identity,H.ident(text)));
  check("creation inverse/"+x.module,x.after.slice(x.after.length)===x.before);
 }
 function apply(s,ops,reverse){
  for(const op of (reverse?[...ops].reverse():ops)){
   const a=reverse?op.after:op.before,b=reverse?op.before:op.after;
   if(s.slice(op.offset,op.offset+a.length)!==a)throw Error("inverse mismatch");
   s=s.slice(0,op.offset)+b+s.slice(op.offset+a.length);
  }return s;
 }
 check("partial forward",apply(I.partial,V.preserved_partial.spans,false)===I.core);
 check("partial inverse",apply(I.core,V.preserved_partial.spans,true)===I.partial);
 check("public partial forward",apply(I.partial_public,V.public_partial.spans,false)===I.core_audit);
 check("public partial inverse",apply(I.core_audit,V.public_partial.spans,true)===I.partial_public);
 check("full audit forward",apply(I.parent_full,V.full_audit.operations,false)===I.full_audit);
 check("full audit inverse",apply(I.full_audit,V.full_audit.operations,true)===I.parent_full);
 const sourceMap=new Map([I.primitive,I.donor,I.core,I.outer].map(x=>[H.ident(x).git_blob,x]));
 for(const [i,d] of V.donor_spans.entries()){
  const from=sourceMap.get(d.from.git_blob),to=sourceMap.get(d.to.git_blob);
  check("donor source offset/"+i,from&&from.slice(d.from_offset,d.from_offset+d.literal.length)===d.literal);
  check("donor selected offset/"+i,to&&to.slice(d.to_offset,d.to_offset+d.literal.length)===d.literal);
  check("donor literal identity/"+i,same(H.ident(d.literal),d.identity));
 }
 check("29 exact helper copies",V.donor_spans.length===29);
 const usedMap=new Map([I.entry,I.accepted,I.second,I.donor].map(x=>[H.ident(x).git_blob,S.scan(x)]));
 for(const d of A.used_public){
  const source=usedMap.get(d.source.git_blob),actual=source&&source.find(x=>x.qualified===d.qualified);
  check("used exact definition/"+d.qualified,actual&&actual.declaration===d.declaration);
 }
 for(const d of A.inherited_full_contracts){
  const actual=parses.inherited.find(x=>x.query===d.query);
  check("inherited contract binding/"+d.query,actual&&actual.type===d.type&&actual.proof===d.proof&&same(actual.args,d.args));
 }
 const cdata=cd.find(x=>x.name==="EightSeventeenCarryData"),bdata=cd.find(x=>x.name==="EightSeventeenBPorts"),odata=od.find(x=>x.name==="EightSeventeenOlderData");
 check("old carry records first",cdata.body.startsWith("EightEntrySystem L W P a r u v q h p g ∧\n  GrowingTenJoin L 0 a r u ∧ EightAcceptedIncoming L a b ∧\n  EightFirstExitData W P u v q h p g"));
 check("whole previous raw and C/E records first",odata.body.startsWith("(EightSeventeenCarryData L W P a r u v q h p g b ∧\n    EightSeventeenBPorts L a b) ∧\n  EightSevenSecondIncoming L b c ∧ EightSevenOuterIncoming L J c e f"));
 check("q6 modes retained",cdata.body.includes("q 6 = 8")&&cdata.body.includes("q 6 = 17"));
 for(const n of [5,14,6,15]){check("A6 carry mode/"+n,cdata.body.includes("a 6 = "+n+" ∧"));check("A6 older mode/"+n,odata.body.includes("a 6 = "+n+" ∧"));}
 check("B true complement",bdata.body.includes("carry b (L - 6) + carry b 5 = 1"));
 check("retained growing outer term",cdata.body.includes("r 6 + 10 * (carry a 7 + carry a (L - 5)) ="));
 check("all original maps retained",cdata.body.includes("EightEntrySystem"));
 check("complete nine states",cdata.body.includes("GrowingCoupledNineAt W P q h p g 5")&&cdata.body.includes("GrowingCoupledNineAt W P q h p g 6"));
 check("epsilon only derived",odata.body.includes("carry b 5 = 1")&&pub.every(x=>!x.binders.includes("epsilon")));
 check("remaining true inner cut",odata.body.includes("carry f (J - 7) ≤ 1")&&odata.body.includes("carry f (J - 6) = (f 6 + carry f (J - 7)) / 10"));
 check("growing E2 outer retained",odata.body.includes("e 6 + 10 * (carry f 7 + carry f (J - 5)) ="));
 check("no new q7 assumption",pub.every(x=>!x.binders.includes("q 7")));
 check("no width import",!I.core.includes("ActualAgeCore")&&!I.outer.includes("ActualAgeCore")&&!I.outer.includes("1377af"));
 check("existing room only",od.find(x=>x.name==="seventeen_older_from_supplied").declaration.includes("have room : 8 < L := old.1.1.1"));
 const zero=od.find(x=>x.name==="zero_mask_outer_impossible").declaration;
 check("zero contradiction actual recurrence",zero.includes("folded_carry_transition c L 7")&&zero.includes("rw [index, cb7, c7] at tr"));
 check("zero growing seventh interior",zero.includes("mapped_growing_cell J L f e 7 width af endF mapF"));
 check("zero reflected phase selected",zero.includes("have cb7 : carry c (L - 7) = 0"));
 check("two module source-only labels",I.core.includes("SOURCE_ONLY_UNCOMPILED")&&I.outer.includes("SOURCE_ONLY_UNCOMPILED"));
 const masked=P.mask(I.core+"\n"+I.outer);
 check("no proof escapes",!/(^|\s)(sorry|admit|axiom|native_decide|unsafe)(\s|$)/m.test(masked));
 check("declared carry owner in full audit",!I.full_audit.includes("FoldedDecimal.carry")&&I.full_audit.includes("DecimalDigits.carry"));
 check("Actual integration reserved",U.scope.includes("Root")&&U.scope.includes("no new Original9"));
 check("28 source topics",T.count===28&&T.topics.length===28);
 check("all execution counters zero",Object.values(A.execution).every(x=>x===0));
 return {schema:"p196.agent295.u17.author-source-data-result.v1",classification:"SOURCE_ONLY_UNCOMPILED",total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks,counts:A.counts,limits:"Executed text,identity,inverse and full-audit comparisons only. No Lean compiler/parser or native run; no provider replay or numeric enumeration."};
}
return {run};
