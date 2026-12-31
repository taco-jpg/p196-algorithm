function check411(I,H,E,R,X,F){
 const checks=[];
 const eq=(name,a,b)=>checks.push({name,pass:JSON.stringify(a)===JSON.stringify(b)});
 const yes=(name,pass)=>checks.push({name,pass:!!pass});
 const norm=s=>R.maskLeanPreservingLength(s).replace(/\s+/g,"").trim();
 const decl=(key,name)=>E.apiDecl(I[key],name,H.ident(I[key]).git_blob);
 const publicDecls=key=>[...R.maskLeanPreservingLength(I[key]).matchAll(/^(?:def|theorem) ([A-Za-z_][A-Za-z_0-9]*)/gm)].map(m=>decl(key,m[1]));
 const A=JSON.parse(I.API),V=JSON.parse(I.INVERSE),S=JSON.parse(I.SUPPLY);
 const own=publicDecls("SOURCE"),par=publicDecls("PARENT_SOURCE");
 const np=own.find(d=>d.name==="TenEightExcludedExitJoinAt");
 const na=own.find(d=>d.name==="ActualTenEightExcludedExitJoinHistory");
 const ne=own.find(d=>d.name==="enrich_same_ten_eight_excluded_exit_join");
 const nr=own.find(d=>d.name==="retain_same_ten_eight_excluded_exit_join");
 const pp=par.find(d=>d.name==="TenEightOuterExcludedAt");
 const pa=par.find(d=>d.name==="ActualTenEightOuterExcludedHistory");
 const pr=par.find(d=>d.name==="retain_same_ten_eight_outer_excluded");
 eq("selected source/API",H.ident(I.SOURCE),A.source);
 eq("selected public/API",H.ident(I.PUBLIC),A.public_audit);
 eq("selected full/API",H.ident(I.FULL),A.full_audit);
 eq("selected source/inverse",H.ident(I.SOURCE),V.new_source);
 eq("source four public declarations",own.map(d=>d.name),["TenEightExcludedExitJoinAt","ActualTenEightExcludedExitJoinHistory","enrich_same_ten_eight_excluded_exit_join","retain_same_ten_eight_excluded_exit_join"]);
 eq("own arities",own.map(d=>d.arity),[7,5,8,9]);
 for(let j=0;j<own.length;j++){
  const d=own[j],a=A.own[j];
  for(const k of ["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration","owner","offset","opens"])eq("own "+d.name+" "+k,d[k],a[k]);
 }
 const imap={parent_source:"PARENT_SOURCE",entry:"ENTRY",seven:"SEVEN",eighteen:"EIGHTEEN",eight:"EIGHT"};
 eq("eleven exact used owner spans",A.used.length,11);
 for(const a of A.used){
  const d=decl(imap[a.input],a.name);
  for(const k of ["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration","owner","offset","opens"])eq("used "+a.name+" "+k,d[k],a[k]);
 }
 for(const [key,id]of Object.entries(V.unchanged_sources))eq("unchanged parent source "+key,H.ident(I[imap[key]]),id);
 const pf=F.rightSpineFields(pp.body,R.maskLeanPreservingLength),nf=F.rightSpineFields(np.body,R.maskLeanPreservingLength);
 const af=F.rightSpineFields(pa.body,R.maskLeanPreservingLength),naf=F.rightSpineFields(na.body,R.maskLeanPreservingLength);
 eq("phase old/new right-spine counts",[pf.length,nf.length],[101,105]);
 eq("Actual old/new right-spine counts",[af.length,naf.length],[49,51]);
 eq("phase whole parent first",nf[0],{kind:"field",text:"TenEightOuterExcludedAt t W P w d p g"});
 eq("Actual whole parent first",naf[0],{kind:"field",text:"ActualTenEightOuterExcludedHistory t P d p g"});
 for(let j=0;j<pf.length;j++)eq("phase retained field "+(j+1),nf[j+1],pf[j]);
 for(let j=0;j<af.length;j++)eq("Actual retained field "+(j+1),naf[j+1],af[j]);
 eq("phase literal whole old body",np.body,"TenEightOuterExcludedAt t W P w d p g ∧\n  "+pp.body+" ∧\n"+V.source_body_retention.phase_suffix);
 eq("Actual literal whole old body",na.body,"ActualTenEightOuterExcludedHistory t P d p g ∧\n  "+pa.body+" ∧\n"+V.source_body_retention.actual_suffix);
 eq("phase suffix three",nf.slice(102).map(x=>norm(x.text)),[
 "(columnSum w W 4 = 8 → columnSum u U 5 = 16 → columnSum w W 5 = 7 → SixteenSevenExitData W P (columnSum w W) (columnSum d P) p g)",
 "(columnSum w W 4 = 8 → columnSum u U 5 = 18 → EighteenExitData W P (columnSum w W) (columnSum d P) p g)",
 "(columnSum w W 4 = 8 → columnSum u U 5 = 16 → columnSum w W 5 = 8 → SixteenEightExitData W P (columnSum w W) (columnSum d P) p g)"
 ].map(norm));
 eq("Actual same w/W guarded suffix",norm(naf[50].text),norm("(columnSum w W 3 = 10 → TenEightExcludedExitJoinAt t W P w d p g)"));
 eq("Original9 binder text",nr.binders,pr.binders);
 eq("Original9 argument list",nr.args,pr.args);
 eq("Original9 recorded supply",S.Original9,pr.binders);
 eq("Original9 arity",nr.arity,9);
 eq("pointwise SAME7",ne.args.slice(0,7),["t","W","P","w","d","p","g"]);
 eq("pointwise no added premise",ne.binders,"(t W P : Nat) (w d p g : Nat → Nat)\n    (history : TenEightOuterExcludedAt t W P w d p g)");
 const pd=F.proofTupleNames(ne.body,"rcases history with"),ad=F.proofTupleNames(nr.body,"rcases selected with");
 eq("101 exact supplied destructor names",pd,S.phase_inputs);
 eq("49 exact Actual destructor names",ad,S.actual_inputs);
 eq("105 exact constructor names",F.proofTupleNames(ne.body,"exact",true),["kept",...pd,"sixteenSeven","eighteenData","sixteenEight"]);
 eq("51 exact Actual constructor names",F.proofTupleNames(nr.body,"exact",true),["parent",...ad,"enrich"]);
 for(let j=0;j<pd.length;j++){if(pf[j].kind==="exists")eq("SAME phase witness "+pd[j],pd[j],pf[j].name);}
 for(let j=0;j<ad.length;j++){if(af[j].kind==="exists")eq("SAME Actual witness "+ad[j],ad[j],af[j].name);}
 const eidx=pd.indexOf("eight");
 eq("retained System/FirstExit field",norm(pf[eidx].text),norm("(columnSum w W 4 = 8 → EightEntrySystem L W P (columnSum a L) (columnSum r M) (columnSum u U) (columnSum v V) (columnSum w W) (columnSum d P) p g ∧ 15 ≤ columnSum u U 5 ∧ EightFirstExitData W P (columnSum u U) (columnSum v V) (columnSum w W) (columnSum d P) p g)"));
 eq("System projection",S.system,"(eight q48).1");
 eq("FirstExit projection",S.first_exit,"(eight q48).2.2");

 const rows="L W P (columnSum a L) (columnSum r M) (columnSum u U) (columnSum v V) (columnSum w W) (columnSum d P) p g";
 const calls=[["SEVEN","sixteen_seven_from_supplied","u16 q57","SixteenSevenExitData"],["EIGHTEEN","eighteen_from_supplied","u18","EighteenExitData"],["EIGHT","sixteen_eight_from_supplied","u16 q58","SixteenEightExitData"]];
 for(const [key,name,selectors,data]of calls){
  const d=decl(key,name);
  eq(name+" one application",ne.body.split(name).length-1,1);
  yes(name+" exact SAME rows/projections/selectors",norm(ne.body).includes(norm("("+name+" "+rows+" (eight q48).1 (eight q48).2.2 "+selectors+").2.2")));
  eq(name+" complete retained conclusion",norm(d.type),norm("EightEntrySystem L W P a r u v q h p g ∧ EightFirstExitData W P u v q h p g ∧ "+data+" W P q h p g"));
  eq(name+" row argument order",d.args.slice(0,11),["L","W","P","a","r","u","v","q","h","p","g"]);
  yes(name+" same System input",norm(d.binders).includes(norm("(system : EightEntrySystem L W P a r u v q h p g)")));
  yes(name+" same FirstExit input",norm(d.binders).includes(norm("(old : EightFirstExitData W P u v q h p g)")));
 }
 eq("one Actual parent call",nr.body.split("retain_same_ten_eight_outer_excluded t P d p g ht old fourth start").length-1,1);
 yes("keep whole pointwise proof",ne.body.includes("have kept := history"));
 yes("keep whole Actual proof",nr.body.includes("have selected := parent"));
 yes("same w/W old callback",nr.body.includes("enrich_same_ten_eight_excluded_exit_join t W P w d p g (oldOuterEnrich q10)"));
 yes("no independent legacy Actual endpoint",!/\bretain_same_ten_(?:sixteen_seven|sixteen_eight|eighteen_exit)\b/.test(R.maskLeanPreservingLength(I.SOURCE)));
 yes("no new witness selection",!/\b(?:Classical\.choose|Nat\.find|choose|previous_columns|canonical_unique)\b/.test(R.maskLeanPreservingLength(I.SOURCE)));
 yes("no placeholders or new axiom",!/\b(?:sorry|admit|axiom|native_decide)\b/.test(R.maskLeanPreservingLength(I.SOURCE)));
 eq("two exact direct imports",[...I.SOURCE.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.TwoEntryActualTenEightOuterExclusion","P196.Direct196Nongrowth.TwoEntryTenSixteenEightReturn"]);
 eq("source options",[...I.SOURCE.matchAll(/^set_option (.+)$/gm)].map(m=>m[1]),["autoImplicit false","Elab.async false"]);
 eq("return import Eight to Eighteen",[...I.EIGHT.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.TwoEntryTenEighteenExitReturn"]);
 eq("return import Eighteen to Seven",[...I.EIGHTEEN.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.TwoEntryTenSixteenSevenReturn"]);
 const pub=X(I.PUBLIC),full=X(I.FULL),old=X(I.PARENT_FULL);
 eq("public four complete assertions",pub.length,4);
 for(let j=0;j<own.length;j++){
  eq("public complete literal type/body/application "+own[j].name,norm(pub[j]),norm(E.publicExample(own[j])));
  eq("public explicit binder list "+own[j].name,E.binderArgs(pub[j].slice(7,R.topBoundary(pub[j],"colon"))),own[j].args);
 }
 const qnames=s=>[...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1].trim());
 eq("public exact axiom queries",qnames(I.PUBLIC),own.map(d=>d.qualified));
 eq("old complete audit count",old.length,297);
 eq("full complete audit count",full.length,329);
 for(let j=0;j<old.length;j++)eq("retained complete prior assertion "+(j+1),full[j],old[j]);
 const legacy={seven:publicDecls("SEVEN"),eighteen:publicDecls("EIGHTEEN"),eight:publicDecls("EIGHT")};
 const extras=[decl("GROWING","same_growing_adjacent_transition"),decl("FIRST_RETURN","guarded_r_column")];
 eq("seven public declaration inventory",[legacy.seven.length,legacy.seven.reduce((n,d)=>n+d.arity,0),legacy.seven.filter(d=>d.kind==="def").length],[7,57,4]);
 const inverseSeven=JSON.parse(I.INVERSE_SEVEN),inverseEighteen=JSON.parse(I.INVERSE_EIGHTEEN),inverseEight=JSON.parse(I.INVERSE_EIGHT);
 const suffixes=[inverseSeven.audit_changes.append,inverseEighteen.audit_splices.append,inverseEight.full_audit.forward.append];
 const expectedGroups=[legacy.seven,[...legacy.eighteen,...extras],legacy.eight];
 const groupExpectedCounts=[[7,57,4],[15,124,7],[6,50,3]];
 let cursor=old.length;
 const allAdded=[];
 for(let g=0;g<3;g++){
  const blocks=X(suffixes[g]),decls=expectedGroups[g];
  const arities=blocks.map(b=>E.binderArgs(b.slice(7,R.topBoundary(b,"colon"))).length);
  const rb=blocks.filter(b=>/\b(?:Iff\.)?rfl\b/.test(R.maskLeanPreservingLength(b))).length;
  eq("added group "+g+" full inventory",[blocks.length,arities.reduce((x,y)=>x+y,0),rb],groupExpectedCounts[g]);
  eq("added group "+g+" owner declaration count",decls.length,blocks.length);
  for(let j=0;j<blocks.length;j++){
   eq("added group "+g+" retained assertion "+j,full[cursor+j],blocks[j]);
   const match=decls.filter(d=>norm(E.publicExample(d))===norm(blocks[j]));
   eq("added group "+g+" literal full owner contract "+j,match.length,1);
   if(match.length===1){allAdded.push(match[0]);eq("added group "+g+" ordered arguments "+j,E.binderArgs(blocks[j].slice(7,R.topBoundary(blocks[j],"colon"))),match[0].args);}
  }
  eq("added group "+g+" full axiom order",qnames(suffixes[g]),allAdded.slice(-blocks.length).map(d=>d.qualified));
  cursor+=blocks.length;
 }
 for(let j=0;j<own.length;j++)eq("full own assertion "+j,full[cursor+j],pub[j]);
 eq("full query order",qnames(I.FULL),[...qnames(I.PARENT_FULL),...allAdded.map(d=>d.qualified),...own.map(d=>d.qualified)]);
 eq("full axiom query count",qnames(I.FULL).length,329);
 eq("full ordered explicit argument count",full.reduce((n,b)=>n+E.binderArgs(b.slice(7,R.topBoundary(b,"colon"))).length,0),2601);
 const rflCount=full.filter(b=>/\brfl\b/.test(R.maskLeanPreservingLength(b))).length;
 const structureCount=full.filter(b=>!/\brfl\b/.test(R.maskLeanPreservingLength(b))&&b.includes("KFourUnitFourPreviousImageCore.SameIncomingDigits")&&b.includes("h.width, h.columns, h.carry_bounds, h.digits")).length;
 eq("complete Iff/equality/structure bodies",[rflCount,structureCount,rflCount+structureCount],[179,1,180]);
 eq("parent audit identity",H.ident(I.PARENT_FULL),V.audit_before);
 eq("full audit inverse identity",H.ident(I.FULL),V.audit_after);
 const sources={inverse_seven:inverseSeven,inverse_eighteen:inverseEighteen,inverse_eight:inverseEight};
 const resolve=path=>path.slice(1).reduce((x,k)=>x[k],sources[path[0]]);
 const prefix=V.audit_recipe.prefix_inputs.map(resolve).join("")+V.audit_recipe.prefix_literal;
 const suffix=V.audit_recipe.suffix_inputs.map(resolve).join("")+V.audit_recipe.suffix_literal+I.PUBLIC.replace(/^import[^\n]*\n/,"");
 eq("whole full-audit exact reconstruction",I.FULL,prefix+I.PARENT_FULL+suffix);
 eq("whole parent recovered by inverse",I.FULL.slice(prefix.length,I.FULL.length-suffix.length),I.PARENT_FULL);
 yes("exact inverse prefix/suffix boundary",I.FULL.startsWith(prefix)&&I.FULL.endsWith(suffix));
 const namespace="Direct196Nongrowth.TwoEntryTenEightExcludedExitJoin";
 const publicScope=[...I.PUBLIC.matchAll(/^(?:open|namespace) (.+)$/gm)].some(m=>m[1].trim()===namespace);
 yes("public new predicate namespace in scope",publicScope);
 const lastPublic=I.FULL.lastIndexOf(I.PUBLIC.replace(/^import[^\n]*\n/,""));
 yes("full new audit contains public block",lastPublic>=0);
 return {schema:"p196.review392.join411.independent-checks.v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_API_ONLY_UNCOMPILED":"FINDINGS",comparisons:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks,inventory:{public:"4/29/2",full:"329/2601/180",pointwise:[101,105],actual:[49,51]},qualification:"Independent source/API/DATA checks. No Lean elaboration, parser, executed axiom output, native acceptance or new exclusion."};
}


function check411Custody(I,H){
 const checks=[],eq=(name,a,b)=>checks.push({name,pass:JSON.stringify(a)===JSON.stringify(b)}),yes=(name,x)=>checks.push({name,pass:!!x});
 const C=JSON.parse(I.AUTHOR_COMPLETE),P=JSON.parse(I.AUTHOR_RECEIPT),A=JSON.parse(I.API);
 eq("original author complete receipt",H.ident(I.AUTHOR_COMPLETE),P.complete);
 eq("original author record count",C.records.length,11);
 eq("original author declared record count",C.record_count,11);
 eq("original author receipt member count",P.members.length,11);
 for(const r of C.records){
  eq("author member whole identity "+r.path,H.ident(r.body),r.identity);
  const z=P.members.filter(x=>x.path===r.path);
  eq("author receipt unique member "+r.path,z.length,1);
  if(z.length===1)eq("author receipt member identity "+r.path,{bytes:z[0].bytes,sha256:z[0].sha256,git_blob:z[0].git_blob},r.identity);
 }
 const record=path=>C.records.find(r=>r.path===path);
 const base={SOURCE:"SOURCE.lean",PUBLIC:"PUBLIC_AUDIT.lean",FULL:"FULL_AUDIT.lean",API:"API.json",INVERSE:"EXACT_INVERSE.json",SUPPLY:"SAME_SUPPLY.json"};
 for(const [key,path]of Object.entries(base))eq("original read body "+key,I[key],record(path).body);
 eq("author declared original counts",C.counts,{public:"4/29/2",full:"329/2601/180",phase:[101,105],actual:[49,51]});
 eq("author original source identity",C.selected.source,H.ident(I.SOURCE));
 eq("author original public audit identity",C.selected.public_audit,H.ident(I.PUBLIC));
 eq("author original full audit identity",C.selected.full_audit,H.ident(I.FULL));
 eq("author source execution boundary",C.execution,{lean_elaboration:false,official_checker:false,new_axiom_output:false,new_native_admissions:0,parent_source_changes:0,enumeration:false});
 const routes=[["SEVEN","AUTHOR_SEVEN_COMPLETE","INVERSE_SEVEN"],["EIGHTEEN","AUTHOR_EIGHTEEN_COMPLETE","INVERSE_EIGHTEEN"],["EIGHT","AUTHOR_EIGHT_COMPLETE","INVERSE_EIGHT"]];
 for(const [source,carrier,inv]of routes){
  const c=JSON.parse(I[carrier]),members=c.records||c.members;
  for(const key of [source,inv]){
   const id=H.ident(I[key]),matches=members.filter(r=>r.identity?.git_blob===id.git_blob);
   eq(key+" exact existing carrier member count",matches.length,1);
   if(matches.length===1){eq(key+" literal carrier body",matches[0].body,I[key]);eq(key+" carrier whole identity",matches[0].identity,id);}
  }
 }
 const names=[["whole_guard","PEER_PARENT","PEER_PARENT_RECEIPT","PARENT_SOURCE"],["seven","PEER_SEVEN","PEER_SEVEN_RECEIPT","SEVEN"],["eighteen","PEER_EIGHTEEN","PEER_EIGHTEEN_RECEIPT","EIGHTEEN"],["eight","PEER_EIGHT","PEER_EIGHT_RECEIPT","EIGHT"]];
 for(const[name,decision,receipt,source]of names){
  const d=JSON.parse(I[decision]),r=JSON.parse(I[receipt]),pin=H.ident(I[decision]);
  eq(name+" reused decision identity",pin,r.decision);
  eq(name+" reused API decision locator",A.dependency_peers[name][0],pin.git_blob);
  eq(name+" reused API complete locator",A.dependency_peers[name][1],r.complete.git_blob);
  eq(name+" reused API receipt locator",A.dependency_peers[name][2],H.ident(I[receipt]).git_blob);
  eq(name+" exact selected source",typeof d.selected_source==="string"?d.selected_source:(d.selected?.source?.git_blob||d.selected?.actual?.git_blob),H.ident(I[source]).git_blob);
  yes(name+" source-only passed status",d.status.startsWith("PASS_SOURCE")&&d.status.includes("UNCOMPILED"));
  yes(name+" no new native status",d.execution?.native===0||(d.native&&d.native.lean_elaboration===false&&d.native.official_checker===false&&d.native.new_admissions===0));
 }
 return{schema:"p196.review392.join411.custody-checks.v1",comparisons:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass),checks,qualification:"Whole-body identities and prior source-peer joins, not Lean proof execution."};
}

