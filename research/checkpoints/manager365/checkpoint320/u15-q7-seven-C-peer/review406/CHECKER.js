function check406(I,H,E,R,X,F) {
 const checks=[],eq=(id,a,b)=>checks.push({id,pass:JSON.stringify(a)===JSON.stringify(b),...(JSON.stringify(a)===JSON.stringify(b)?{}:{actual:a,expected:b})}),yes=(id,b)=>checks.push({id,pass:!!b});
 const norm=s=>R.maskLeanPreservingLength(s).replace(/\s+/g," ").trim();
 const parse=b=>{const p=R.topBoundary(b,"assign"),h=b.slice(7,p).trim(),c=R.topBoundary(h,"colon");if(p<0||c<0)throw Error("assertion boundary");return{binders:h.slice(0,c).trim(),type:h.slice(c+1).trim(),args:E.binderArgs(h.slice(0,c)),proof:b.slice(p+2).trim().replace(/^by\s*/,"")};};
 const audit=s=>{const blocks=X(s),records=blocks.map(parse),queries=[...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1].trim());return{blocks,records,queries,counts:[blocks.length,records.reduce((n,r)=>n+r.args.length,0),records.filter(r=>/^(?:exact (?:Iff\.rfl|rfl)$|funext\b|constructor\b)/.test(r.proof)).length]};};
 const A=JSON.parse(I.API),V=JSON.parse(I.INVERSE),S=JSON.parse(I.SUPPLY),C=JSON.parse(I.AUTHOR_COMPLETE),T=JSON.parse(I.AUTHOR_RECEIPT);
 eq("raw immutable pin",H.ident(I.RAW).git_blob,"5e0ed504880c9398b8d16c719a08b433d4c9d2b1");eq("actual immutable pin",H.ident(I.ACTUAL).git_blob,"6aecb9f0fee208758b2f78c191f69b868a430557");
 eq("complete immutable pin",H.ident(I.AUTHOR_COMPLETE).git_blob,"3698204669b5aac99c5c143a7e97ab9dcf40ab85");eq("complete receipt identity",H.ident(I.AUTHOR_COMPLETE),T.complete);eq("author record count",C.records.length,27);eq("receipt record count",T.whole_records,27);
 C.records.forEach((r,j)=>{eq("author member identity "+r.path,H.ident(r.body),r.identity);eq("standalone whole read "+r.path,I.READBACKS[j].body,r.body);eq("receipt member "+r.path,T.records[j],{path:r.path,...r.identity,whole_read_rehash_pass:true});});
 const paths={RAW:"RAW.lean",ACTUAL:"ACTUAL.lean",RAW_PUBLIC:"RAW_PUBLIC.lean",ACTUAL_PUBLIC:"ACTUAL_PUBLIC.lean",PUBLIC:"NEW_PUBLIC.lean",FULL:"FULL_AUDIT.lean",API:"FULL_API.json",INVERSE:"EXACT_INVERSE.json",SUPPLY:"SAME_SUPPLY.json",PARENT_B:"parents/B_F90.lean",PARENT_ACTUAL:"parents/ACTUAL_B587.lean",FOUNDATION:"owners/FOUNDATION_8A865.lean",STEP:"owners/SAME_NONGROWING_618E.lean",WORD:"owners/WORD_PREFIX_B83.lean"};
 for(const [k,p]of Object.entries(paths))eq("whole selected member "+k,I[k],C.records.find(x=>x.path===p).body);
 eq("API raw identity",H.ident(I.RAW),A.selected.raw);eq("API actual identity",H.ident(I.ACTUAL),A.selected.actual);
 const rm="P196.Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor",am="P196.Direct196Nongrowth.TwoEntryActualTenEightSevenSecondAncestor";
 eq("raw sole import",[...I.RAW.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.TwoEntryTenEightSevenAcceptedPredecessor"]);
 eq("actual exact imports",[...I.ACTUAL.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[rm,"P196.Direct196Nongrowth.TwoEntryActualTenEightSevenAncestorPorts"]);
 for(const [name,s]of [["raw",I.RAW],["actual",I.ACTUAL]]){eq(name+" options",[...s.matchAll(/^set_option .+$/gm)].map(m=>m[0]),["set_option autoImplicit false","set_option Elab.async false"]);yes(name+" no proof admission",!/(?:\bsorry\b|\badmit\b|\bnative_decide\b|^axiom\s|^unsafe\s)/m.test(R.maskLeanPreservingLength(s)));yes(name+" no shared-width import",!/^import .*TwoEntryActualSharedLateRoom$/m.test(s));}
 const decls=s=>[...s.matchAll(/^(?:private )?(?:def|theorem) ([A-Za-z_]\w*)/gm)].map(m=>E.apiDecl(s,m[1],H.ident(s).git_blob));
 const rd=decls(I.RAW),ad=decls(I.ACTUAL),all=[...rd,...ad],pub=all.filter(d=>!d.declaration.startsWith("private ")),by=(n,group=all)=>group.find(d=>d.name===n);
 eq("all new declarations",all.length,18);eq("new public declarations",pub.length,9);eq("new private declarations",all.length-pub.length,9);
 eq("API public order",A.public.map(d=>d.qualified),pub.map(d=>d.qualified));
 for(const d of all){const m=[...A.public,...A.private].find(m=>m.qualified===d.qualified);yes("API entry "+d.qualified,!!m);for(const k of ["name","qualified","namespace","kind","header","binders","args","arity","type","body","declaration"])eq("API "+d.qualified+" "+k,d[k],m?.[k]);eq("API source "+d.qualified,m.source.git_blob,d.owner);}
 const rp=audit(I.RAW_PUBLIC),ap=audit(I.ACTUAL_PUBLIC),np=audit(I.PUBLIC),full=audit(I.FULL),old=audit(I.PARENT_FULL),rf=audit(I.RAW_FULL);
 eq("raw public inventory",rp.counts,[5,42,3]);eq("actual public inventory",ap.counts,[4,29,2]);eq("combined public inventory",np.counts,[9,71,5]);eq("old full inventory",old.counts,[251,1929,140]);eq("raw full inventory",rf.counts,[256,1971,143]);eq("selected full inventory",full.counts,[260,2000,145]);
 eq("full query count",full.queries.length,260);eq("distinct full queries",new Set(full.queries).size,260);
 eq("API inventories",A.counts,{raw:{queries:5,arguments:42,bodies:3},actual:{queries:4,arguments:29,bodies:2},new:{queries:9,arguments:71,bodies:5},inherited:{queries:251,arguments:1929,bodies:140},full:{queries:260,arguments:2000,bodies:145}});
 for(const [key,name]of [["RAW_PUBLIC","raw_public"],["ACTUAL_PUBLIC","actual_public"],["PUBLIC","combined_public"],["RAW_FULL","raw_full"],["FULL","full"]])eq("API audit "+name,H.ident(I[key]),A.audits[name]);
 old.blocks.forEach((b,j)=>{eq("inherited assertion "+(j+1),full.blocks[j],b);eq("inherited query "+(j+1),full.queries[j],old.queries[j]);});
 pub.forEach((d,j)=>{eq("new complete assertion "+d.qualified,np.blocks[j],E.publicExample(d));eq("new full assertion "+d.qualified,full.blocks[251+j],np.blocks[j]);eq("new query "+d.qualified,np.queries[j],d.qualified);eq("new full query "+d.qualified,full.queries[251+j],d.qualified);eq("full explicit arguments "+d.qualified,np.records[j].args,d.args);});
 eq("raw public exact assertion slice",rp.blocks,np.blocks.slice(0,5));eq("actual public exact assertion slice",ap.blocks,np.blocks.slice(5));eq("raw full assertion prefix",rf.blocks,full.blocks.slice(0,256));eq("raw full query prefix",rf.queries,full.queries.slice(0,256));
 yes("actual carry owner",I.FULL.includes("#print axioms DecimalDigits.carry\n")&&!I.FULL.includes("FoldedDecimal.carry"));
 eq("inverse added files",V.files.length,2);
 V.files.forEach((v,j)=>{const body=j===0?I.RAW:I.ACTUAL;eq("addition module "+j,v.module,j===0?rm:am);eq("addition old empty "+j,v.before,"");eq("addition before hash "+j,H.ident(v.before),v.before_identity);eq("addition new literal "+j,v.after,body);eq("addition after hash "+j,H.ident(v.after),v.after_identity);eq("addition exact forward "+j,v.before+v.after,body);eq("addition exact reverse "+j,body.slice(v.after.length),v.before);});
 eq("inverse immutable parents",V.immutable_parents,[H.ident(I.PARENT_B),H.ident(I.PARENT_ACTUAL)]);
 eq("literal parent audit construction",V.audit_construction.prefix+I.PARENT_FULL+V.audit_construction.suffix,I.FULL);eq("inverse parent audit",H.ident(I.PARENT_FULL),V.audit_construction.parent);eq("inverse selected audit",H.ident(I.FULL),V.audit_construction.selected);
 const parentMain=E.apiDecl(I.PARENT_B,"eight_seven_accepted_predecessor","f90");
 eq("full raw old result",V.raw_full_old_result,parentMain.type);
 for(const n of ["Cell","actual_ng_cell"]){const d=by(n,rd),parent=E.apiDecl(I.PARENT_B,n,"f90"),meta=V.copied_helpers.find(x=>x.name===n);eq("copied private helper "+n,d.declaration,parent.declaration);eq("helper inverse before "+n,meta.before,parent.declaration);eq("helper inverse after "+n,meta.after,d.declaration);eq("helper exact donor "+n,meta.donor,H.ident(I.PARENT_B));}
 const bodies=[I.PARENT_B,I.PARENT_ACTUAL];
 for(const m of A.used_public){const s=bodies.find(s=>H.ident(s).git_blob===m.source.git_blob),d=E.apiDecl(s,m.name,m.source.git_blob);for(const k of ["qualified","header","binders","args","arity","type","body","declaration"])eq("imported API "+m.qualified+" "+k,d[k],m[k]);}
 for(const m of A.used_primitive_owners){const s=m.name==="canonical_admissible"?I.FOUNDATION:m.name==="SameNongrowingFourStep"?I.STEP:I.WORD;eq("primitive owner "+m.qualified,H.ident(s),m.source);yes("primitive full declaration "+m.qualified,s.includes(m.declaration));if(m.offset!==undefined)eq("primitive exact offset "+m.qualified,s.slice(m.offset,m.offset+m.declaration.length),m.declaration);if(m.identity)eq("primitive exact span identity "+m.qualified,H.ident(m.declaration),m.identity);}
 const field=d=>F.rightSpineFields(d.body,R.maskLeanPreservingLength),metaFields=fs=>fs.map(x=>x.kind==="exists"?{exists:x.name}:{field:norm(x.text)});
 const oldPoint=E.apiDecl(I.PARENT_ACTUAL,"TenEightSevenAncestorPhaseAt","b587"),newPoint=by("TenEightSevenSecondPhaseAt",ad),oldActual=E.apiDecl(I.PARENT_ACTUAL,"ActualTenEightSevenAncestorHistory","b587"),newActual=by("ActualTenEightSevenSecondHistory",ad);
 for(const [key,o,n,count,oldName,newName]of [["pointwise",oldPoint,newPoint,[93,95],"TenEightSevenAncestorPhaseAt","TenEightSevenSecondPhaseAt"],["actual",oldActual,newActual,[41,43],"ActualTenEightSevenAncestorHistory","ActualTenEightSevenSecondHistory"]]){
  const of=field(o),nf=field(n),v=V.actual_templates[key],sm=S.field_transport[key];
  eq("field counts "+key,[of.length,nf.length],count);eq("full old first "+key,nf[0].text,oldName+(key==="pointwise"?" t W P w d p g":" t P d p g"));eq("literal old sequence "+key,nf.slice(1,-1),of);
  of.forEach((x,j)=>eq("unchanged "+key+" field "+(j+1),nf[j+1],x));
  eq("template old source "+key,v.old_source,H.ident(I.PARENT_ACTUAL));eq("template old header "+key,v.old_header,o.header);eq("template new header "+key,v.selected_header,n.header);eq("template old body "+key,v.old_body,o.body);eq("template new body "+key,v.selected_body,n.body);eq("template counts "+key,[v.old_fields,v.new_fields],count);
  const normalizedMeta=xs=>xs.map(x=>x.exists!==undefined?{exists:x.exists}:{field:norm(x.field)});
  eq("metadata old fields "+key,normalizedMeta(sm.old_fields),metaFields(of));eq("metadata new fields "+key,normalizedMeta(sm.new_fields),metaFields(nf));
  const proof=key==="pointwise"?by("enrich_same_ten_eight_seven_second",ad):by("retain_same_ten_eight_seven_second",ad);
  const names=F.proofTupleNames(proof.body,key==="pointwise"?"rcases history with":"rcases selected with"),out=F.proofTupleNames(proof.body,"exact",true);
  eq("destructure full length "+key,names.length,of.length);eq("SAME ordered constructor "+key,out,[key==="pointwise"?"retained":"parent",...names,key==="pointwise"?"second":"enrich"]);eq("metadata ordered names "+key,sm.destruct_names,names);
 }
 const endpoint=by("retain_same_ten_eight_seven_second",ad),oldEndpoint=E.apiDecl(I.PARENT_ACTUAL,"retain_same_ten_eight_seven_ancestor","b587");
 eq("literal Original9 binders",endpoint.binders,oldEndpoint.binders);eq("literal Original9 argument order",endpoint.args,oldEndpoint.args);eq("Original9 count",endpoint.arity,9);eq("API Original9 binders",A.original_nine_binders,endpoint.binders);eq("supply Original9 binders",S.original_nine.binders,endpoint.binders);
 eq("one original actual parent call",(endpoint.body.match(/retain_same_ten_eight_seven_ancestor/g)||[]).length,1);
 yes("SAME original input application",endpoint.body.includes("retain_same_ten_eight_seven_ancestor t P d p g ht old fourth start"));
 yes("SAME existing q10 phase",endpoint.body.includes("(ancestorPhase q10)"));
 const supply=by("supply_same_second_incoming",ad),before=E.apiDecl(I.STEP,"SameNongrowingFourStep","618e"),stepFields=field(before);
 eq("step full field count",stepFields.length,8);eq("step canonical field",stepFields[0].text,"Canonical (orbit 196 (t-1)) e K");eq("step equality field",stepFields[1].text,"K = L");eq("step map field",norm(stepFields[3].text),"(∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i)");
 eq("step zero terminal field",stepFields[4].text,"DecimalDigits.carry (columnSum e K) K = 0");
 const sn=F.proofTupleNames(supply.body,"rcases beforeC with");eq("beforeC exact destructure",sn,["hc","hHK","_nextWidth","mapC","endC","_prefixB","prefixC","_noOverflow"]);
 yes("explicit H=L derivation",supply.body.includes("have hHL : H = L := by omega"));yes("canonical exact owner",supply.body.includes("NormalizationBridge.canonical_admissible"));yes("canonical same clock and witness",supply.body.includes("(orbit 196 (s - 1)) c H hc"));
 eq("three explicit width rewrites",(supply.body.match(/rw \[← hHL\]/g)||[]).length,3);yes("no ambiguous subst width",!/\bsubst\b/.test(supply.body));
 yes("map selected at exact original bound",supply.body.includes("have selected := mapC i (by omega)"));
 yes("full prefix exact owners",supply.body.includes("simpa [SevenColumnProjection.wordPrefix, SevenColumnProjection.segment] using prefixC"));
 yes("all four SAME C coefficients",supply.type==="EightSevenSecondIncoming L (columnSum b K) (columnSum c H)");
 const enrich=by("enrich_same_ten_eight_seven_second",ad);
 yes("SAME C clock application",enrich.body.includes("supply_same_second_incoming ((t - 9) - 1)\n      L K H b c beforeB.2.1 beforeC"));
 eq("one supply call",(enrich.body.match(/supply_same_second_incoming/g)||[]).length,1);eq("one B theorem call",(enrich.body.match(/eight_seven_accepted_predecessor/g)||[]).length,1);eq("one C theorem call",(enrich.body.match(/eight_seven_second_predecessor/g)||[]).length,1);
 for(const t of ["(eight q8).1","residual q8 u15 q68","allReturns q8 u15 q68","ancestors q8 u15 q68","(accepted q8).1","⟨acceptedResult, sameC⟩"])yes("exact supplied join "+t,enrich.body.includes(t));
 yes("all four guarded inputs",enrich.body.includes("intro q8 u15 q68 q77"));
 yes("SAME complete call parameters",enrich.body.includes("(columnSum b K) (columnSum c H) ⟨acceptedResult, sameC⟩).2 q77"));
 const chain=by("same_earlier_four_cell_restriction",rd);
 eq("cell-chain full arguments",chain.args,["L","b","c","room","earlier","b3","b4","b5","b6"]);
 yes("ordinary C3 internally derived",chain.body.includes("have low3 : carry c 3 = 1 := by\n    simp only [carry, c0, c1, c2] <;> decide"));
 for(const j of [3,4,5,6,7]){yes("actual SAME C cell "+j,chain.body.includes("actual_ng_cell L c "+j+" ac terminal"));yes("actual SAME C map "+j,chain.body.includes("rw [mapC "+j+" "));}
 eq("five actual C cells",(chain.body.match(/actual_ng_cell L c/g)||[]).length,5);yes("no coefficient8 or9 map",!chain.body.includes("mapC 8")&&!chain.body.includes("mapC 9"));
 for(const [name,type]of [["c_third","out = 1 ∧ inner = 1"],["c_fourth","x = 14 ∧ out = 1 ∧ inner = 0"],["c_fifth","x = 3 ∧ out = 0 ∧ inner = 0"],["c_sixth","x = 5 ∧ out = 0 ∧ inner = 1"],["c_seventh_not_eighteen","y ≠ 18"]])eq("full local conclusion "+name,by(name,rd).type,type);
 const incoming=by("EightSevenSecondIncoming",rd),incFields=field(incoming);
 eq("C incoming full fields",incFields.map(x=>norm(x.text)),["Admissible L c","carry c L = 0","(∀ i, i < L → nextColumns c L i = b i)","c 0 = 2","c 1 = 14","c 2 = 11","c 3 = 17"]);
 const chainBody=by("EightSevenCChain",rd);
 eq("chain full field count",field(chainBody).length,12);
 eq("chain last conclusion",field(chainBody).at(-1).text,"b 7 ≠ 18");
 const main=by("eight_seven_second_predecessor",rd);
 yes("retains entire f90 input result",main.binders.includes(parentMain.type));yes("retains entire f90 output result",main.type.includes(parentMain.type));
 const oldType=main.binders.slice(main.binders.indexOf("(old :")+6,-1).trim(),first=F.rightSpineFields(main.type,R.maskLeanPreservingLength)[0].text;
 eq("entire raw supplied old first",norm(first.slice(1,-1)),norm(oldType));yes("literal raw old constructor",main.body.includes("refine ⟨old, ?_⟩"));
 yes("raw room exact retained system path",main.body.includes("have room : 8 < L := previous.1.1.1.1"));
 yes("existing B3 exact incoming projection",main.body.includes("exact value3"));
 yes("raw SAME C application",main.body.includes("L b c (by omega) old.2 b3 b4 b5 b6"));
 const selected=by("selected_b_prefix",rd);
 eq("selected B prefix exact",selected.type,"b 4 = 9 ∧ b 5 = 7 ∧ b 6 = 11 ∧ b 7 = 18");
 yes("selected B requires both A guards",selected.binders.includes("(a63 : a 6 = 3) (a718 : a 7 = 18)"));
 const data=by("EightSevenSecondAncestorData",rd),df=field(data);
 eq("new data full field count",df.length,5);eq("old full B data first",df[0].text,"EightSevenAcceptedData L W P a r u v q h p g b");
 eq("same C data second",df[1].text,"EightSevenSecondIncoming L b c");eq("only exact A subphase excluded",df[2].text,"¬ (a 6 = 3 ∧ a 7 = 18)");
 eq("low phase remains",df[3].text,"(a 6 = 3 → a 7 = 9)");eq("high phase remains",df[4].text,"(a 7 = 18 → a 6 = 12)");
 yes("conditional q7-only result",main.type.endsWith("(q 7 = 7 → EightSevenSecondAncestorData L W P a r u v q h p g b c)"));
 const oldData=E.apiDecl(I.PARENT_B,"EightSevenAcceptedData","f90");
 yes("full return retained in existing data",oldData.body.includes("∀ returnIndex, FirstGReturn P g 7 returnIndex →\n    RetainedPostReturn W P q h p g 7 returnIndex ∧"));
 yes("new sources create no return",!/\b(?:Nat\.find|Classical\.choose|choose\s)/.test(I.RAW+I.ACTUAL));
 const peer=JSON.parse(I.B_PEER),add=JSON.parse(I.LATER_PEER);
 eq("closed B peer exact source",peer.selected.source,H.ident(I.PARENT_B));eq("closed B peer status",peer.verdict,"PASS_SOURCE_API_ONLY_UNCOMPILED");
 eq("later peer addendum source",add.source,H.ident(I.PARENT_B));eq("later peer addendum decision",add.peer.decision,H.ident(I.B_PEER));eq("later peer addendum preserves original",add.original_pending_metadata_preserved,true);
 eq("source-only status",A.status,"SOURCE_ONLY_UNCOMPILED");yes("execution metadata zero",Object.values(A.execution).every(x=>x===0));
 return {schema:"p196.392.q77-CB.independent-checks.v1",status:checks.every(x=>x.pass)?"PASS_TEXT_DATA_API_ONLY":"CHECK_FAILURE",total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,counts:{raw:rp.counts,actual:ap.counts,public:np.counts,old_full:old.counts,raw_full:rf.counts,full:full.counts,declarations:all.length,private:all.length-pub.length,pointwise:[93,95],actual_fields:[41,43]},scope:"Source/text/DATA comparisons only. Mathematical review is separate; no Lean, host, provider, native, fixture, ref or budget action."};
}
return {check406};